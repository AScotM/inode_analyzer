#!/usr/bin/env python3
import argparse
import errno
import math
import re
import resource
import platform
import collections
import concurrent.futures as cf
import datetime
import fnmatch
import grp
import hashlib
import heapq
import json
import os
import pwd
import signal
import stat
import sys
import tempfile
import threading
import time
from pathlib import Path
VERSION = '4.1.0'
STOP = threading.Event()
KINDS = {
    stat.S_IFREG: 'regular',
    stat.S_IFDIR: 'directory',
    stat.S_IFLNK: 'symlink',
    stat.S_IFIFO: 'fifo',
    stat.S_IFSOCK: 'socket',
    stat.S_IFBLK: 'block',
    stat.S_IFCHR: 'character',
}

def human(n):
    v = float(n)
    for unit in (
        'B',
        'KiB',
        'MiB',
        'GiB',
        'TiB',
        'PiB',
    ):
        if abs(v) < 1024 or unit == 'PiB':
            return f'{v:.1f} {unit}'
        v /= 1024

def identity(s):
    return (s.st_dev, s.st_ino)

def fingerprint(s):
    return (
        *identity(s),
        s.st_size,
        s.st_mtime_ns,
        s.st_ctime_ns,
    )

def inspect(path, depth, ancestors, follow):
    try:
        s = os.lstat(path)
        target = None
        broken = False
        if stat.S_ISLNK(s.st_mode):
            try:
                target = os.stat(path)
            except FileNotFoundError:
                broken = True
            except OSError:
                pass
        return (
            path,
            depth,
            ancestors,
            s,
            target if follow else None,
            broken,
            None,
        )
    except OSError as e:
        return (
            path,
            depth,
            ancestors,
            None,
            None,
            False,
            e,
        )

def digest(record):
    path, expected = (record['path'], record['fingerprint'])
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
        with os.fdopen(fd, 'rb') as f:
            before = os.fstat(f.fileno())
            if not stat.S_ISREG(before.st_mode) or list(fingerprint(before)) != expected:
                return None
            h = hashlib.sha256()
            while not STOP.is_set():
                chunk = f.read(1024 * 1024)
                if not chunk:
                    return h.hexdigest() if fingerprint(os.fstat(f.fileno())) == fingerprint(before) else None
                h.update(chunk)
    except OSError:
        return None

def atomic_json(path, data):
    path = os.path.abspath(path)
    fd, tmp = tempfile.mkstemp(prefix='.inode-', dir=os.path.dirname(path))
    try:
        with os.fdopen(fd, 'w') as f:
            json.dump(
                data,
                f,
                indent=2,
                ensure_ascii=True,
            )
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)

class Analyzer:

    def __init__(self, args):
        self.a = args
        self.root = os.path.abspath(args.path)
        self.root_dev = os.lstat(self.root).st_dev
        self.now = time.time()
        self.monotonic_start = time.monotonic()
        self.counts = collections.Counter()
        self.distributions = {k: collections.Counter() for k in (
            'extensions',
            'owners',
            'groups',
            'permissions',
            'age',
            'size',
            'security',
            'errors',
        )}
        self.seen = set()
        self.visited_dirs = set()
        self.links = {}
        self.candidates = collections.defaultdict(list)
        self.dirs = collections.defaultdict(lambda: [0, 0])
        self.mounts = {}
        self.heaps = collections.defaultdict(list)
        self.logical = self.allocated = self.path_bytes = 0
        self.duplicates = []
        self.errors = []
        self.users = {}
        self.groups = {}
        self.serial = 0
        self.skipped = 0
        self.inventory = {}
        self.device_counts = collections.Counter()
        self.device_bytes = collections.Counter()
        self.uid_counts = collections.Counter()
        self.gid_counts = collections.Counter()

    def excluded(self, path):
        return any((fnmatch.fnmatch(path, p) or fnmatch.fnmatch(os.path.basename(path), p) for p in self.a.exclude))

    def error(self, path, exc):
        key = str(getattr(
            exc,
            'errno',
            None,
        ))
        self.distributions['errors'][key] += 1
        if len(self.errors) < self.a.samples:
            self.errors.append({
                'path': path,
                'error': str(exc),
            })

    def top(self, name, score, record):
        self.serial += 1
        heap = self.heaps[name]
        heapq.heappush(heap, (score, self.serial, record))
        if len(heap) > self.a.samples:
            heapq.heappop(heap)

    def owner(self, value, group=False):
        cache = self.groups if group else self.users
        if value not in cache:
            try:
                cache[value] = grp.getgrgid(value).gr_name if group else pwd.getpwuid(value).pw_name
            except (KeyError, OSError):
                cache[value] = str(value)
        return cache[value]

    def capacity(self, path, dev):
        if dev in self.mounts:
            return
        try:
            v = os.statvfs(path)
            self.mounts[dev] = {
                'path': path,
                'device': dev,
                'inodes': v.f_files,
                'free_inodes': v.f_ffree,
                'available_inodes': v.f_favail,
                'inode_percent': round(100 * (v.f_files - v.f_ffree) / v.f_files, 2) if v.f_files else None,
                'bytes': v.f_blocks * v.f_frsize,
                'available_bytes': v.f_bavail * v.f_frsize,
            }
        except OSError as e:
            self.error(path, e)

    def consume(self, result):
        path, depth, ancestors, s, target, broken, error = result
        if error:
            self.error(path, error)
            return None
        if self.a.one_filesystem and s.st_dev != self.root_dev:
            self.skipped += 1
            return None
        kind = KINDS.get(stat.S_IFMT(s.st_mode), 'other')
        if kind == 'regular' and self.a.age is not None and (self.now - s.st_mtime > self.a.age * 86400):
            return None
        self.counts[kind] += 1
        self.counts['observed_paths'] += 1
        if self.a.inventory:
            self.inventory[path] = {
                'device': s.st_dev,
                'inode': s.st_ino,
                'kind': kind,
                'size': s.st_size,
                'allocated': s.st_blocks * 512,
                'mode': stat.S_IMODE(s.st_mode),
                'uid': s.st_uid,
                'gid': s.st_gid,
                'mtime_ns': s.st_mtime_ns,
                'ctime_ns': s.st_ctime_ns,
                'nlink': s.st_nlink,
                'atime_ns': s.st_atime_ns,
            }
        key = identity(s)
        fresh = key not in self.seen
        self.seen.add(key)
        if kind != 'symlink':
            self.capacity(path, s.st_dev)
        if broken:
            self.counts['broken_symlinks'] += 1
        if kind == 'regular':
            self.path_bytes += s.st_size
            for parent in ancestors:
                self.dirs[parent][0] += s.st_size
                self.dirs[parent][1] += 1
            if s.st_nlink > 1:
                link = self.links.setdefault(key, {
                    'device': s.st_dev,
                    'inode': s.st_ino,
                    'nlink': s.st_nlink,
                    'observed': 0,
                    'paths': [],
                })
                link['observed'] += 1
                if len(link['paths']) < self.a.samples:
                    link['paths'].append(path)
            if fresh:
                self.regular(path, s)
        if fresh:
            self.device_counts[s.st_dev] += 1
            self.device_bytes[s.st_dev] += s.st_blocks * 512
            self.uid_counts[s.st_uid] += 1
            self.gid_counts[s.st_gid] += 1
            self.logical += s.st_size
            self.allocated += s.st_blocks * 512
            if kind != 'symlink':
                flags = []
                if s.st_mode & stat.S_ISUID:
                    flags.append('suid')
                if s.st_mode & stat.S_ISGID:
                    flags.append('sgid')
                if s.st_mode & stat.S_IWOTH:
                    flags.append('world_writable')
                for flag in flags:
                    self.distributions['security'][flag] += 1
                    self.top(
                        'security_' + flag,
                        s.st_size,
                        {
                            'path': path,
                            'mode': oct(stat.S_IMODE(s.st_mode)),
                        },
                    )
        directory = s if kind == 'directory' else target
        if directory is not None and stat.S_ISDIR(directory.st_mode):
            if self.a.one_filesystem and directory.st_dev != self.root_dev:
                self.skipped += 1
                return None
            dkey = identity(directory)
            if dkey in self.visited_dirs:
                self.counts['directory_aliases'] += 1
                return None
            self.visited_dirs.add(dkey)
            self.capacity(path, directory.st_dev)
            if self.a.max_depth is None or depth < self.a.max_depth:
                return (path, depth, ancestors)
        return None

    def regular(self, path, s):
        size = s.st_size
        allocated = s.st_blocks * 512
        owner, group = (self.owner(s.st_uid), self.owner(s.st_gid, True))
        record = {
            'path': path,
            'size': size,
            'allocated': allocated,
            'mtime_ns': s.st_mtime_ns,
            'ctime_ns': s.st_ctime_ns,
            'atime_ns': s.st_atime_ns,
            'device': s.st_dev,
            'inode': s.st_ino,
            'nlink': s.st_nlink,
            'owner': owner,
            'group': group,
            'mode': oct(stat.S_IMODE(s.st_mode)),
            'fingerprint': list(fingerprint(s)),
        }
        d = self.distributions
        d['extensions'][Path(path).suffix.lower() or '(none)'] += 1
        d['owners'][owner] += 1
        d['groups'][group] += 1
        d['permissions'][record['mode']] += 1
        age = (self.now - s.st_mtime) / 86400
        d['age'][next((label for limit, label in [
            (0, 'future'),
            (1, '<1 day'),
            (7, '<7 days'),
            (30, '<30 days'),
            (365, '<365 days'),
            (float('inf'), '>=365 days'),
        ] if age < limit))] += 1
        d['size'][next((label for limit, label in [
            (1024, '<1 KiB'),
            (1048576, '<1 MiB'),
            (10485760, '<10 MiB'),
            (1073741824, '<1 GiB'),
            (float('inf'), '>=1 GiB'),
        ] if size < limit))] += 1
        self.counts['unique_regular'] += 1
        if size == 0:
            self.counts['empty_files'] += 1
        if size > allocated:
            self.counts['sparse_candidates'] += 1
            self.top(
                'sparse',
                size - allocated,
                record,
            )
        self.top(
            'largest',
            size,
            record,
        )
        self.top(
            'oldest',
            -s.st_mtime_ns,
            record,
        )
        self.top(
            'newest',
            s.st_mtime_ns,
            record,
        )
        if self.a.duplicates and size:
            self.candidates[size].append(record)

    def scan(self):
        root = self.consume(inspect(
            self.root,
            0,
            (),
            self.a.symlinks,
        )) if not self.excluded(self.root) else None
        pending = collections.deque([root] if root else [])
        workers = self.a.threads if self.a.deep else 1
        if self.a.low_impact:
            workers = min(workers, 2)
        with cf.ThreadPoolExecutor(max_workers=workers) as pool:
            while pending and (not STOP.is_set()):
                path, depth, ancestors = pending.popleft()
                try:
                    with os.scandir(path) as entries:
                        batch = []
                        count = 0

                        def flush():
                            for result in pool.map(lambda x: inspect(
                                x,
                                depth + 1,
                                (*ancestors, path),
                                self.a.symlinks,
                            ), batch):
                                child = self.consume(result)
                                if child is not None:
                                    pending.append(child)
                            batch.clear()
                        for entry in entries:
                            if STOP.is_set():
                                break
                            count += 1
                            if self.excluded(entry.path):
                                continue
                            batch.append(entry.path)
                            if len(batch) >= workers * 8:
                                flush()
                                if self.a.low_impact:
                                    time.sleep(0.005)
                        if batch:
                            flush()
                        if count == 0 and (not STOP.is_set()):
                            self.counts['empty_dirs'] += 1
                except OSError as e:
                    self.error(path, e)
        if self.a.duplicates and (not STOP.is_set()):
            self.find_duplicates()

    def find_duplicates(self):
        for size, records in self.candidates.items():
            if STOP.is_set():
                break
            if len(records) < 2:
                continue
            hashes = collections.defaultdict(list)
            for record in records:
                if STOP.is_set():
                    break
                h = digest(record)
                if h:
                    hashes[h].append(record)
                else:
                    self.counts['hash_skipped'] += 1
                if self.a.low_impact:
                    time.sleep(0.005)
            for h, group in hashes.items():
                if len(group) > 1:
                    self.duplicates.append({
                        'sha256': h,
                        'size': size,
                        'paths': [r['path'] for r in group],
                        'redundant_logical_bytes': size * (len(group) - 1),
                    })
        self.duplicates.sort(key=lambda x: x['redundant_logical_bytes'], reverse=True)

    def report(self):
        return {
            'schema': 3,
            'version': VERSION,
            'root': self.root,
            'timestamp': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'duration': time.monotonic() - self.monotonic_start,
            'interrupted': STOP.is_set(),
            'options': {k: getattr(self.a, k) for k in (
                'age',
                'exclude',
                'max_depth',
                'one_filesystem',
                'symlinks',
                'duplicates',
            )},
            'counts': dict(self.counts),
            'unique_inodes': len(self.seen),
            'logical_bytes': self.logical,
            'allocated_bytes': self.allocated,
            'regular_path_bytes': self.path_bytes,
            'skipped_mounts': self.skipped,
            'distributions': {k: dict(v) for k, v in self.distributions.items()},
            'rankings': {k: [r for _, _, r in sorted(v, reverse=True)] for k, v in self.heaps.items()},
            'directories': [{
                'path': p,
                'logical_path_bytes': v[0],
                'regular_paths': v[1],
            } for p, v in sorted(
                self.dirs.items(),
                key=lambda x: x[1][0],
                reverse=True,
            )[:self.a.samples]],
            'hard_links': list(self.links.values()),
            'filesystems': list(self.mounts.values()),
            'duplicates': self.duplicates,
            'errors': self.errors,
            'inventory': self.inventory if self.a.inventory else None,
            'device_counts': {str(k): v for k, v in self.device_counts.items()},
            'device_bytes': {str(k): v for k, v in self.device_bytes.items()},
            'uid_counts': dict(self.uid_counts),
            'gid_counts': dict(self.gid_counts),
        }

def load(path):
    with open(path) as f:
        data = json.load(f)
    if not isinstance(data, dict) or data.get('schema') != 3:
        raise ValueError('Expected version 3 JSON snapshot')
    return data

def compare(old, new):
    if old['root'] != new['root'] or old['options'] != new['options']:
        raise ValueError('Snapshot roots or scan options differ')
    return {
        'partial': old['interrupted'] or new['interrupted'] or bool(old['distributions']['errors'] or new['distributions']['errors'] or old['counts'].get('hash_skipped') or new['counts'].get('hash_skipped')),
        'unique_inodes': new['unique_inodes'] - old['unique_inodes'],
        'allocated_bytes': new['allocated_bytes'] - old['allocated_bytes'],
        'logical_bytes': new['logical_bytes'] - old['logical_bytes'],
        'counts': {k: new['counts'].get(k, 0) - old['counts'].get(k, 0) for k in sorted(old['counts'].keys() | new['counts'].keys())},
    }

def plot(data, path):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig, axes = plt.subplots(
        2,
        2,
        figsize=(12, 8),
        layout='constrained',
    )
    for ax, key in zip(axes.flat, (
        'size',
        'age',
        'extensions',
        'owners',
    )):
        pairs = sorted(
            data['distributions'][key].items(),
            key=lambda x: x[1],
            reverse=True,
        )[:12]
        ax.barh([p[0] for p in pairs][::-1], [p[1] for p in pairs][::-1])
        ax.set_title(key.title())
    fig.suptitle('Inode Analyzer — ' + data['root'])
    fig.savefig(path, dpi=150)
    plt.close(fig)

def main():
    p = argparse.ArgumentParser(description='Linux filesystem intelligence (GPL-3.0-only)')
    p.add_argument(
        'path',
        nargs='?',
        default='.',
    )
    for flag in (
        'deep',
        'duplicates',
        'symlinks',
        'one-filesystem',
        'low-impact',
        'security',
        'sparse',
        'inode-pressure',
        'quiet',
        'no-rich',
        'dry-run',
        'inventory',
        'compact',
        'no-color',
    ):
        p.add_argument('--' + flag, action='store_true')
    for flag, default in [
        ('threads', 4),
        ('samples', 20),
        ('age', None),
        ('max-depth', None),
    ]:
        p.add_argument(
            '--' + flag,
            type=int,
            default=default,
        )
    for flag in (
        'json',
        'plot',
        'save-state',
        'load-state',
        'compare',
    ):
        p.add_argument('--' + flag)
    p.add_argument('--csv')
    p.add_argument(
        '--section',
        action='append',
        default=[],
    )
    p.add_argument(
        '--exclude',
        action='append',
        default=[],
    )
    p.add_argument(
        '--version',
        action='version',
        version=VERSION,
    )
    p.add_argument('--mount-info', action='store_true', help='Inspect Linux mount namespace')
    p.add_argument('--xattrs', action='store_true', help='Inventory extended attribute names and SELinux labels')
    p.add_argument('--extent-probe', action='store_true', help='Probe sparse data and hole ranges on sampled files')
    p.add_argument('--query', help='Filter inventory paths using a glob')
    p.add_argument('--min-size', type=int, default=0, help='Minimum bytes for inventory query')
    p.add_argument('--inode-warning', type=float, default=80.0)
    p.add_argument('--inode-critical', type=float, default=95.0)
    p.add_argument('--max-probe-ranges', type=int, default=4096)
    a = p.parse_args()
    if not 0 <= a.inode_warning <= a.inode_critical <= 100:
        p.error('Invalid inode pressure thresholds')
    if a.min_size < 0 or a.max_probe_ranges < 1:
        p.error('Invalid probe limits')
    if a.xattrs or a.query or a.extent_probe or a.csv or a.security:
        a.inventory = True
    if not 1 <= a.threads <= 128 or a.samples < 1 or any((v is not None and v < 0 for v in (a.age, a.max_depth))):
        p.error('Invalid numeric argument')
    if a.dry_run:
        print(json.dumps(vars(a), indent=2))
        return 0
    signal.signal(signal.SIGINT, lambda *_: STOP.set())
    try:
        if a.load_state:
            data = load(a.load_state)
        else:
            analyzer = Analyzer(a)
            analyzer.scan()
            data = analyzer.report()
        if not a.load_state:
            data['forensics'] = ForensicAnalysis(data, a).run()
        if a.compare:
            baseline = load(a.compare)
            data['comparison'] = compare(baseline, data)
            data['inventory_delta'] = inventory_delta(baseline, data)
        if a.csv:
            export_csv(a.csv, data)
        for output in (a.json, a.save_state):
            if output:
                atomic_json(output, data)
        if not a.quiet:
            dashboard = Dashboard(data, a)
            dashboard.render()
            if 'forensics' in a.section or (not a.section and not a.compact):
                render_forensics(dashboard, data)
        if a.plot:
            plot(data, a.plot)
        return 130 if data['interrupted'] else 1 if data['distributions']['errors'] or data['counts'].get('hash_skipped') else 0
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        ImportError,
    ) as e:
        print(f'inode-analyzer: {e}', file=sys.stderr)
        return 2
import csv
import shutil
import unicodedata

def safe_text(value):
    return ''.join((ch if unicodedata.category(ch) not in ('Cc', 'Cf', 'Cs') else repr(ch)[1:-1] for ch in str(value)))

def integer(value):
    return f'{value:,}'

def timestamp(value):
    try:
        return datetime.datetime.fromtimestamp(value / 1000000000, datetime.timezone.utc).astimezone().isoformat(timespec='seconds')
    except (ValueError, OverflowError, OSError):
        return str(value)

def inventory_delta(old, new):
    before = old.get('inventory')
    after = new.get('inventory')
    if before is None or after is None:
        return None
    added = sorted(after.keys() - before.keys())
    removed = sorted(before.keys() - after.keys())
    changed = []
    for path in sorted(before.keys() & after.keys()):
        fields = {key: {
            'before': before[path].get(key),
            'after': after[path].get(key),
        } for key in before[path].keys() | after[path].keys() if before[path].get(key) != after[path].get(key)}
        if fields:
            changed.append({
                'path': path,
                'fields': fields,
            })
    return {
        'added': added,
        'removed': removed,
        'changed': changed,
    }

def export_csv(path, data):
    inventory = data.get('inventory')
    if inventory is None:
        raise ValueError('CSV export requires --inventory or an inventory snapshot')
    fields = [
        'path',
        'device',
        'inode',
        'kind',
        'size',
        'allocated',
        'mode',
        'uid',
        'gid',
        'mtime_ns',
        'ctime_ns',
        'atime_ns',
        'nlink',
    ]
    destination = os.path.abspath(path)
    fd, temporary = tempfile.mkstemp(prefix='.inode-csv-', dir=os.path.dirname(destination))
    try:
        with os.fdopen(
            fd,
            'w',
            newline='',
            encoding='utf-8',
            errors='backslashreplace',
        ) as stream:
            writer = csv.DictWriter(stream, fieldnames=fields, extrasaction='ignore')
            writer.writeheader()
            for name, record in sorted(inventory.items()):
                name = safe_text(name)
                if name.startswith((
                    '=',
                    '+',
                    '-',
                    '@',
                )):
                    name = "'" + name
                writer.writerow({
                    'path': name,
                    **record,
                })
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, destination)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)

class Dashboard:

    def __init__(self, data, args):
        self.data = data
        self.args = args
        self.console = None
        self.width = shutil.get_terminal_size((100, 24)).columns
        if not args.no_rich:
            try:
                from rich.console import Console
                self.console = Console(
                    markup=False,
                    highlight=False,
                    no_color=args.no_color,
                )
            except ImportError:
                pass

    def table(self, title, description, headers, rows):
        rows = [tuple(safe_text(value) for value in row) for row in rows]
        if not rows:
            return
        if self.console:
            from rich import box
            from rich.table import Table
            from rich.text import Text
            table = Table(
                box=box.SIMPLE_HEAD,
                header_style='bold cyan',
                border_style='bright_black',
                padding=(0, 1),
                expand=False,
            )
            for index, header in enumerate(headers):
                table.add_column(header, overflow='fold', justify='left',
                                 style='white' if index == 0 else 'cyan')
            for row in rows:
                table.add_row(*(Text(value) for value in row))
            self.console.print(Text(title.upper(), style='bold bright_cyan'))
            self.console.print(table)
            if not self.args.compact:
                self.console.print(Text(description, style='dim'))
        else:
            print('\n' + title.upper())
            widths = [max(len(h), min(48, max(len(r[i]) for r in rows)))
                      for i, h in enumerate(headers)]
            while sum(widths) + 2 * (len(widths) - 1) > max(40, self.width):
                index = max(range(len(widths)), key=widths.__getitem__)
                if widths[index] <= 8:
                    break
                widths[index] -= 1
            import textwrap
            def line(values):
                print('  '.join(v.ljust(w) for v, w in zip(values, widths)).rstrip())
            line(headers)
            line(['─' * w for w in widths])
            for row in rows:
                cells = [textwrap.wrap(v, w, replace_whitespace=False) or ['']
                         for v, w in zip(row, widths)]
                for i in range(max(map(len, cells))):
                    line([c[i] if i < len(c) else '' for c in cells])
            if not self.args.compact:
                print(description)

    def render(self):
        sections = self.args.section
        unknown = set(sections) - set(SECTION_METHODS)
        if unknown:
            raise ValueError('Unknown sections: ' + ', '.join(sorted(unknown)))
        if not sections:
            sections = [
                'summary',
                'capacity',
                'types',
                'security',
                'errors',
            ] if self.args.compact else SECTION_METHODS
        for section in sections:
            if section != 'forensics':
                getattr(self, 'show_' + section)()

    def show_summary(self):
        d = self.data
        self.table(
            'INODE ANALYZER ' + VERSION,
            'Observed metadata; not an atomic filesystem snapshot.',
            ['Metric', 'Value'],
            [
                ('Scan root', d['root']),
                ('Unique inodes', integer(d['unique_inodes'])),
                ('Logical size', human(d['logical_bytes'])),
                ('Allocated size', human(d['allocated_bytes'])),
                ('Regular path size', human(d['regular_path_bytes'])),
                ('Elapsed', f"{d['duration']:.2f} seconds"),
                ('Interrupted', 'Yes' if d['interrupted'] else 'No'),
                ('Skipped mount entries', integer(d['skipped_mounts'])),
            ],
        )

    def show_capacity(self):
        rows = []
        for fs in self.data['filesystems']:
            percent = fs['inode_percent']
            bar = 'Unknown' if percent is None else ('━' * min(12, max(0, round(percent * 12 / 100)))).ljust(12, '·') + f' {percent:.1f}%'
            rows.append((
                fs['path'],
                bar,
                integer(fs['free_inodes']),
                human(fs['available_bytes']),
            ))
        self.table(
            'Filesystem capacity',
            'Filesystem-wide capacity, not just the scanned subtree.',
            [
                'Observed at',
                'Inode use',
                'Free inodes',
                'Available bytes',
            ],
            rows,
        )

    def show_types(self):
        self.table(
            'Object counts',
            'Path counts and unique-file counters have different scopes.',
            ['Object / counter', 'Count'],
            [(key.replace('_', ' ').title(), integer(value)) for key, value in sorted(self.data['counts'].items())],
        )

    def distribution(self, key, title, description):
        values = self.data['distributions'].get(key, {})
        if key == 'errors':
            values = {f"{ERROR_CATALOG.get(name, {}).get('symbol', name)}: {ERROR_CATALOG.get(name, {}).get('description', 'Unknown error')}": count for name, count in values.items()}
        total = sum(values.values())
        rows = []
        for name, count in sorted(values.items(), key=lambda item: (-item[1], item[0]))[:self.args.samples]:
            ratio = count / total if total else 0
            bar = ('━' * round(ratio * 12)).ljust(12, '·')
            rows.append((
                name,
                integer(count),
                f'{ratio:.1%}',
                bar,
            ))
        self.table(
            title,
            description,
            [
                'Category',
                'Count',
                'Share',
                'Distribution',
            ],
            rows,
        )

    def ranking(self, key, title, description):
        rows = []
        for record in self.data['rankings'].get(key, [])[:self.args.samples]:
            rows.append((
                record['path'],
                human(record['size']),
                human(record['allocated']),
                timestamp(record['mtime_ns']),
                record['mode'],
            ))
        self.table(
            title,
            description,
            [
                'Path',
                'Logical',
                'Allocated',
                'Modified',
                'Mode',
            ],
            rows,
        )

    def show_security(self):
        self.distribution(
            'security',
            'Permission observations',
            'Flags are observations, not confirmed vulnerabilities; categories overlap.',
        )
        for key in ('suid', 'sgid', 'world_writable'):
            self.table(
                key.replace('_', ' ').upper(),
                'Sample paths with this permission bit.',
                ['Path', 'Mode'],
                [(r['path'], r['mode']) for r in self.data['rankings'].get('security_' + key, [])[:self.args.samples]],
            )

    def show_directories(self):
        self.table(
            'Largest directory trees',
            'Recursive regular path bytes; hard links may contribute multiple times.',
            [
                'Directory',
                'Logical bytes',
                'Regular paths',
            ],
            [(r['path'], human(r['logical_path_bytes']), integer(r['regular_paths'])) for r in self.data['directories'][:self.args.samples]],
        )

    def show_links(self):
        self.table(
            'Hard-link groups',
            'Observed names versus link count reported by the filesystem.',
            [
                'Sample path',
                'Device',
                'Inode',
                'Observed / total',
            ],
            [(
                r['paths'][0],
                r['device'],
                r['inode'],
                f"{r['observed']} / {r['nlink']}",
            ) for r in self.data['hard_links'][:self.args.samples]],
        )

    def show_duplicates(self):
        self.table(
            'Duplicate content',
            'Matching SHA-256 across distinct inodes; logical redundancy is not guaranteed reclaimable space.',
            [
                'Paths',
                'File size',
                'Redundant logical',
            ],
            [('; '.join(r['paths']), human(r['size']), human(r['redundant_logical_bytes'])) for r in self.data['duplicates'][:self.args.samples]],
        )

    def show_errors(self):
        self.distribution(
            'errors',
            'Scan error codes',
            'All recorded errors, including those outside the sample limit.',
        )
        self.table(
            'Error samples',
            'Paths that could not be inspected.',
            ['Path', 'Error'],
            [(r['path'], r['error']) for r in self.data['errors']],
        )
        if self.data['counts'].get('hash_skipped'):
            self.table(
                'Hash failures',
                'Files skipped during content verification.',
                ['Metric', 'Count'],
                [('Skipped hashes', self.data['counts']['hash_skipped'])],
            )

    def show_comparison(self):
        comparison = self.data.get('comparison')
        if comparison:
            self.table(
                'Snapshot changes',
                'Current report minus baseline.',
                ['Metric', 'Delta'],
                [(k, v) for k, v in comparison.items() if k != 'counts'] + list(comparison['counts'].items()),
            )
        delta = self.data.get('inventory_delta')
        if delta is not None:
            self.table(
                'Path-level changes',
                'Renames appear as removal and addition; changes are metadata comparisons.',
                ['Change', 'Count'],
                [(k, len(v)) for k, v in delta.items()],
            )
            for key in ('added', 'removed'):
                self.table(
                    key.title() + ' paths',
                    'Sample of inventory changes.',
                    ['Path'],
                    [(p,) for p in delta[key][:self.args.samples]],
                )
            self.table(
                'Modified paths',
                'Changed metadata fields.',
                ['Path', 'Fields'],
                [(r['path'], ', '.join(sorted(r['fields']))) for r in delta['changed'][:self.args.samples]],
            )

    def show_devices(self):
        counts = self.data.get('device_counts', {})
        sizes = self.data.get('device_bytes', {})
        self.table(
            'Observed device usage',
            'Unique observed inodes and allocated bytes per device.',
            [
                'Device',
                'Inodes',
                'Allocated',
            ],
            [(key, integer(value), human(sizes.get(key, 0))) for key, value in counts.items()],
        )

    def show_numeric_owners(self):
        for key, title in [('uid_counts', 'Numeric user IDs'), ('gid_counts', 'Numeric group IDs')]:
            self.table(
                title,
                'All unique observed inode types.',
                ['ID', 'Inodes'],
                [(k, integer(v)) for k, v in sorted(self.data.get(key, {}).items(), key=lambda item: -item[1])[:self.args.samples]],
            )

    def show_extensions(self):
        self.distribution(
            'extensions',
            'File extensions',
            'Unique regular files by final suffix.',
        )

    def show_owners(self):
        self.distribution(
            'owners',
            'File owners',
            'Unique regular files by resolved owner.',
        )

    def show_groups(self):
        self.distribution(
            'groups',
            'File groups',
            'Unique regular files by resolved group.',
        )

    def show_permissions(self):
        self.distribution(
            'permissions',
            'Permission modes',
            'Unique regular files by octal mode.',
        )

    def show_age(self):
        self.distribution(
            'age',
            'Modification age',
            'Age at scan start.',
        )

    def show_size(self):
        self.distribution(
            'size',
            'File size distribution',
            'Logical size of unique regular files.',
        )

    def show_largest(self):
        self.ranking(
            'largest',
            'Largest files',
            'Ranked by logical size.',
        )

    def show_oldest(self):
        self.ranking(
            'oldest',
            'Oldest files',
            'Ranked by modification timestamp.',
        )

    def show_newest(self):
        self.ranking(
            'newest',
            'Newest files',
            'Ranked by modification timestamp.',
        )

    def show_sparse(self):
        self.ranking(
            'sparse',
            'Sparse candidates',
            'Ranked by logical minus allocated bytes; compression can also explain differences.',
        )

    def show_inventory_file_types(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['kind']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by object type',
            'Unique inode totals derived from the optional path inventory.',
            ['Object type', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_user_ids(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['uid']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by user id',
            'Unique inode totals derived from the optional path inventory.',
            ['User ID', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_group_ids(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['gid']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by group id',
            'Unique inode totals derived from the optional path inventory.',
            ['Group ID', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_link_counts(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['nlink']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by link count',
            'Unique inode totals derived from the optional path inventory.',
            ['Link count', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_device_ids(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['device']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by device id',
            'Unique inode totals derived from the optional path inventory.',
            ['Device ID', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_mode_bits(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        totals = collections.defaultdict(lambda: [0, 0, 0])
        seen = set()
        for record in inventory.values():
            identity = (record['device'], record['inode'])
            if identity in seen:
                continue
            seen.add(identity)
            category = record['mode']
            totals[category][0] += 1
            totals[category][1] += record['size']
            totals[category][2] += record['allocated']
        rows = []
        for category, values in sorted(
            totals.items(),
            key=lambda item: (-item[1][0], item[0]),
        )[:self.args.samples]:
            rows.append(
                (
                    category,
                    integer(values[0]),
                    human(values[1]),
                    human(values[2]),
                )
            )
        self.table(
            'Inventory by permission mode',
            'Unique inode totals derived from the optional path inventory.',
            ['Permission mode', 'Inodes', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_executable(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'regular' and record['mode'] & 0o111):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Executable regular files',
            f'At least one execute bit is set. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_unreadable(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'regular' and not record['mode'] & 0o444):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Files without read bits',
            f'No traditional read permission bits; ACLs and privileges may differ. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_sticky(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'directory' and record['mode'] & 0o1000):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Sticky directories',
            f'Sticky bit restricts removal and rename in shared directories. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_shared(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'regular' and record['nlink'] > 1):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Multiply linked regular files',
            f'Multiple directory entries may refer to the same inode. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_zero(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'regular' and record['size'] == 0):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Zero-length regular files',
            f'Empty files may still consume filesystem metadata. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_future(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['mtime_ns'] > self.scan_timestamp_ns()):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Future modification timestamps',
            f'May indicate clock skew or explicitly assigned timestamps. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_allocated(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] == 'regular' and record['allocated'] > record['size']):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Allocation exceeds logical size',
            f'Block rounding or preallocation can explain the difference. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def show_inventory_special(self):
        inventory = self.data.get('inventory')
        if inventory is None:
            return
        rows = []
        count = 0
        for path, record in inventory.items():
            if not (record['kind'] in ('fifo', 'socket', 'block', 'character')):
                continue
            count += 1
            if len(rows) >= self.args.samples:
                continue
            rows.append(
                (
                    path,
                    record['kind'],
                    oct(record['mode']),
                    human(record['size']),
                    human(record['allocated']),
                )
            )
        self.table(
            'Special objects',
            f'Special objects are inspected as metadata, never read for content. Matching paths: {count:,}.',
            ['Path', 'Type', 'Mode', 'Logical', 'Allocated'],
            rows,
        )

    def scan_timestamp_ns(self):
        end = datetime.datetime.fromisoformat(self.data['timestamp'])
        return int((end.timestamp() - self.data['duration']) * 1_000_000_000)

SECTION_METHODS = [
    'summary',
    'capacity',
    'types',
    'devices',
    'numeric_owners',
    'extensions',
    'owners',
    'groups',
    'permissions',
    'age',
    'size',
    'largest',
    'oldest',
    'newest',
    'sparse',
    'directories',
    'links',
    'duplicates',
    'security',
    'errors',
    'comparison',
]
SECTION_METHODS.extend(['inventory_file_types', 'inventory_user_ids', 'inventory_group_ids', 'inventory_link_counts', 'inventory_device_ids', 'inventory_mode_bits', 'inventory_executable', 'inventory_unreadable', 'inventory_sticky', 'inventory_shared', 'inventory_zero', 'inventory_future', 'inventory_allocated', 'inventory_special'])

ERROR_CATALOG = {
    str(number): {
        'symbol': symbol,
        'description': os.strerror(number),
    }
    for number, symbol in errno.errorcode.items()
}

SECTION_METHODS.append('forensics')

class MountNamespace:
    def __init__(self, filename='/proc/self/mountinfo'):
        self.filename = filename
        self.entries = []
        self.errors = []

    @staticmethod
    def decode(value):
        return re.sub(r'\\([0-7]{3})', lambda match: chr(int(match.group(1), 8)), value)

    def parse(self, line):
        left, right = line.rstrip('\n').split(' - ', 1)
        fields = left.split()
        details = right.split()
        if len(fields) < 6 or len(details) < 3:
            raise ValueError('Malformed mountinfo entry')
        major, minor = map(int, fields[2].split(':'))
        return {
            'mount_id': int(fields[0]),
            'parent_id': int(fields[1]),
            'major': major,
            'minor': minor,
            'device': os.makedev(major, minor),
            'root': self.decode(fields[3]),
            'mountpoint': self.decode(fields[4]),
            'options': fields[5].split(','),
            'propagation': fields[6:],
            'filesystem': details[0],
            'source': self.decode(details[1]),
            'super_options': details[2].split(','),
        }

    def read(self):
        try:
            with open(self.filename, encoding='utf-8', errors='surrogateescape') as stream:
                for number, line in enumerate(stream, 1):
                    try:
                        self.entries.append(self.parse(line))
                    except (ValueError, IndexError) as exc:
                        self.errors.append({'line': number, 'error': str(exc)})
        except OSError as exc:
            self.errors.append({'error': str(exc)})
        return self.entries

    def relevant(self, root):
        result = []
        for entry in self.entries:
            point = entry['mountpoint']
            try:
                common = os.path.commonpath([root, point])
            except ValueError:
                continue
            if common in (root, point):
                result.append(entry)
        return sorted(result, key=lambda entry: entry['mountpoint'])


class AllocationStatistics:
    def __init__(self):
        self.count = 0
        self.logical = 0
        self.allocated = 0
        self.excess = 0
        self.deficit = 0
        self.zero_allocated = 0
        self.small_files = 0
        self.mean = 0.0
        self.m2 = 0.0
        self.histogram = collections.Counter()

    def add(self, record):
        size = record['size']
        allocated = record['allocated']
        self.count += 1
        self.logical += size
        self.allocated += allocated
        self.excess += max(0, allocated - size)
        self.deficit += max(0, size - allocated)
        if size and not allocated:
            self.zero_allocated += 1
        if 0 < size < 4096:
            self.small_files += 1
        delta = size - self.mean
        self.mean += delta / self.count
        self.m2 += delta * (size - self.mean)
        bucket = size.bit_length() - 1 if size else -1
        self.histogram[bucket] += 1

    def percentile_range(self, fraction):
        if not self.count:
            return None
        threshold = max(1, math.ceil(self.count * fraction))
        cumulative = 0
        for bucket, count in sorted(self.histogram.items()):
            cumulative += count
            if cumulative >= threshold:
                if bucket == -1:
                    return [0, 0]
                return [1 << bucket, (1 << (bucket + 1)) - 1]
        return None

    def report(self):
        return {
            'regular_inodes': self.count,
            'logical_bytes': self.logical,
            'allocated_bytes': self.allocated,
            'allocation_excess_bytes': self.excess,
            'allocation_deficit_bytes': self.deficit,
            'nonempty_zero_allocated': self.zero_allocated,
            'sub_4k_files': self.small_files,
            'mean_size': self.mean,
            'size_stddev': math.sqrt(max(0, self.m2 / self.count)) if self.count else 0,
            'median_size_range': self.percentile_range(0.5),
            'p95_size_range': self.percentile_range(0.95),
            'p99_size_range': self.percentile_range(0.99),
        }


class AttributeInspector:
    def __init__(self, limit):
        self.limit = limit
        self.names = collections.Counter()
        self.labels = collections.Counter()
        self.errors = collections.Counter()
        self.samples = []
        self.inspected = 0

    def inspect(self, path):
        try:
            names = os.listxattr(path, follow_symlinks=False)
        except OSError as exc:
            self.errors[errno.errorcode.get(exc.errno, str(exc.errno))] += 1
            return
        self.inspected += 1
        self.names.update(names)
        if 'security.selinux' in names:
            try:
                raw = os.getxattr(path, 'security.selinux', follow_symlinks=False)
                label = raw.rstrip(b'\0').decode('utf-8', 'replace')
                self.labels[label] += 1
            except OSError as exc:
                self.errors[errno.errorcode.get(exc.errno, str(exc.errno))] += 1
        interesting = [name for name in names if name.startswith(('security.', 'system.posix_acl'))]
        if interesting and len(self.samples) < self.limit:
            self.samples.append({'path': path, 'attributes': interesting})

    def report(self):
        return {
            'inspected': self.inspected,
            'attribute_names': dict(self.names),
            'selinux_labels': dict(self.labels),
            'errors': dict(self.errors),
            'samples': self.samples,
        }


class ExtentInspector:
    def __init__(self, max_operations):
        self.max_operations = max_operations

    def inspect(self, path, record):
        result = {'path': path, 'data_bytes': 0, 'hole_bytes': 0, 'ranges': 0}
        if not hasattr(os, 'SEEK_HOLE'):
            return {**result, 'status': 'unsupported'}
        try:
            descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
            try:
                before = os.fstat(descriptor)
                expected = (record['device'], record['inode'], record['size'], record['mtime_ns'], record['ctime_ns'])
                if fingerprint(before) != expected or not stat.S_ISREG(before.st_mode):
                    return {**result, 'status': 'changed'}
                position = 0
                size = before.st_size
                while position < size and result['ranges'] < self.max_operations and not STOP.is_set():
                    try:
                        data = os.lseek(descriptor, position, os.SEEK_DATA)
                    except OSError as exc:
                        if exc.errno != errno.ENXIO:
                            raise
                        result['hole_bytes'] += size - position
                        position = size
                        break
                    data = min(data, size)
                    result['hole_bytes'] += data - position
                    if data == size:
                        position = size
                        break
                    hole = min(size, os.lseek(descriptor, data, os.SEEK_HOLE))
                    if hole <= data:
                        raise ValueError('Non-advancing extent offset')
                    result['data_bytes'] += hole - data
                    result['ranges'] += 1
                    position = hole
                unchanged = fingerprint(os.fstat(descriptor)) == fingerprint(before)
                result['status'] = 'changed' if not unchanged else 'complete' if position == size else 'partial'
            finally:
                os.close(descriptor)
        except (OSError, ValueError) as exc:
            result['status'] = 'unavailable'
            result['error'] = str(exc)
        return result


class ForensicAnalysis:
    def __init__(self, data, args):
        self.data = data
        self.args = args
        self.inventory = data.get('inventory')
        self.allocation = AllocationStatistics()
        self.attributes = AttributeInspector(args.samples)
        self.findings = collections.Counter()
        self.examples = collections.defaultdict(list)
        self.query_results = []
        self.query_count = 0
        self.extent_candidates = []
        self.user_cache = {}
        self.group_cache = {}
        self.seen = set()
        self.start = time.monotonic()

    def finding(self, name, path):
        self.findings[name] += 1
        if len(self.examples[name]) < self.args.samples:
            self.examples[name].append(path)

    def known_owner(self, value, group=False):
        cache = self.group_cache if group else self.user_cache
        if value not in cache:
            try:
                if group:
                    grp.getgrgid(value)
                else:
                    pwd.getpwuid(value)
                cache[value] = True
            except KeyError:
                cache[value] = False
            except OSError:
                cache[value] = None
        return cache[value]

    def inspect_permissions(self, path, record):
        mode = record['mode']
        kind = record['kind']
        if kind == 'symlink':
            return
        if self.known_owner(record['uid']) is False:
            self.finding('unresolved_uid', path)
        if self.known_owner(record['gid'], True) is False:
            self.finding('unresolved_gid', path)
        if kind == 'directory' and mode & 0o002 and not mode & 0o1000:
            self.finding('world_writable_directory_without_sticky', path)
        if kind == 'regular':
            if mode & 0o002 and mode & 0o111:
                self.finding('world_writable_executable', path)
            if mode & 0o6000 and mode & 0o022:
                self.finding('writable_setid_file', path)
            if mode & 0o111 and not mode & 0o444:
                self.finding('execute_bits_without_read_bits', path)
            if mode & 0o4000 and record['uid'] == 0:
                self.finding('root_owned_setuid', path)

    def inspect_inventory(self):
        if self.inventory is None:
            return
        for path, record in self.inventory.items():
            if STOP.is_set():
                break
            if self.args.query and fnmatch.fnmatch(path, self.args.query) and record['size'] >= self.args.min_size:
                self.query_count += 1
                if len(self.query_results) < self.args.samples:
                    self.query_results.append({'path': path, **record})
            key = (record['device'], record['inode'])
            if key in self.seen:
                continue
            self.seen.add(key)
            self.inspect_permissions(path, record)
            if self.args.xattrs:
                self.attributes.inspect(path)
            if record['kind'] != 'regular':
                continue
            self.allocation.add(record)
            if self.args.extent_probe and record['size'] > record['allocated']:
                candidate = (record['size'] - record['allocated'], path, record)
                heapq.heappush(self.extent_candidates, candidate)
                if len(self.extent_candidates) > self.args.samples:
                    heapq.heappop(self.extent_candidates)

    def pressure(self):
        rows = []
        for filesystem in self.data['filesystems']:
            percent = filesystem['inode_percent']
            if percent is None:
                status = 'unknown'
            elif percent >= self.args.inode_critical:
                status = 'critical'
            elif percent >= self.args.inode_warning:
                status = 'warning'
            else:
                status = 'normal'
            rows.append({**filesystem, 'pressure': status})
        return rows

    def link_coverage(self):
        groups = self.data['hard_links']
        return {
            'groups': len(groups),
            'observed_names': sum(group['observed'] for group in groups),
            'groups_with_unobserved_names': sum(group['observed'] < group['nlink'] for group in groups),
            'unobserved_names_estimate': sum(max(0, group['nlink'] - group['observed']) for group in groups),
        }

    def run(self):
        self.inspect_inventory()
        result = {
            'inventory_available': self.inventory is not None,
            'pressure': self.pressure(),
            'link_coverage': self.link_coverage(),
            'allocation': self.allocation.report() if self.inventory is not None else None,
            'permission_findings': dict(self.findings),
            'permission_samples': dict(self.examples),
            'query': {'pattern': self.args.query, 'matches': self.query_count, 'samples': self.query_results} if self.args.query else None,
            'runtime': {
                'python': platform.python_version(),
                'kernel': platform.release(),
                'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            },
        }
        if self.args.mount_info:
            namespace = MountNamespace()
            namespace.read()
            result['mount_namespace'] = namespace.relevant(self.data['root'])
            result['mount_errors'] = namespace.errors
        if self.args.xattrs:
            result['attributes'] = self.attributes.report()
        if self.args.extent_probe:
            inspector = ExtentInspector(min(4096, self.args.max_probe_ranges))
            result['extents'] = []
            for _, path, record in sorted(self.extent_candidates, reverse=True):
                if STOP.is_set():
                    break
                result['extents'].append(inspector.inspect(path, record))
        result['coverage'] = scan_coverage(self.data)
        result['duration'] = time.monotonic() - self.start
        result['interrupted'] = STOP.is_set()
        if STOP.is_set():
            self.data['interrupted'] = True
        return result


def render_forensics(dashboard, data):
    report = data.get('forensics')
    if not report:
        return
    dashboard.table(
        'Inode pressure assessment',
        'Thresholds apply to filesystem-wide inode utilization.',
        ['Filesystem', 'Utilization', 'Status'],
        [(row['path'], row['inode_percent'], row['pressure']) for row in report['pressure']],
    )
    dashboard.table(
        'Hard-link coverage',
        'Unobserved names may be outside the scan scope.',
        ['Metric', 'Count'],
        report['link_coverage'].items(),
    )
    if report['allocation'] is not None:
        rows = []
        for key, value in report['allocation'].items():
            if key.endswith('_bytes'):
                value = human(value)
            elif isinstance(value, list):
                value = ' to '.join(human(item) for item in value)
            elif isinstance(value, float):
                value = f'{value:,.2f}'
            rows.append((key.replace('_', ' ').title(), value))
        dashboard.table('Allocation profile', 'Percentiles are logarithmic bucket ranges, not exact quantiles.', ['Metric', 'Value'], rows)
    dashboard.table(
        'Permission findings',
        'Metadata observations require contextual review; not vulnerability verdicts.',
        ['Finding', 'Unique inodes', 'Example'],
        [(key, value, report['permission_samples'][key][0]) for key, value in report['permission_findings'].items()],
    )
    dashboard.table(
        'Mount namespace',
        'Mounts containing or below the scan root; bind mounts may share a device.',
        ['Mountpoint', 'Filesystem', 'Source', 'Options'],
        [(row['mountpoint'], row['filesystem'], row['source'], ','.join(row['options'])) for row in report.get('mount_namespace', [])],
    )
    attributes = report.get('attributes')
    if attributes:
        for key, title in [('attribute_names', 'Extended attributes'), ('selinux_labels', 'SELinux labels'), ('errors', 'Attribute inspection errors')]:
            dashboard.table(title, 'Unique observed inodes; attribute values other than SELinux labels are not collected.', ['Name', 'Count'], sorted(attributes[key].items()))
    dashboard.table(
        'Sparse extent probes',
        'SEEK_DATA and SEEK_HOLE are filesystem-reported logical ranges, not physical extents.',
        ['Path', 'Data', 'Holes', 'Status'],
        [(row['path'], human(row['data_bytes']), human(row['hole_bytes']), row['status']) for row in report.get('extents', [])],
    )
    query = report.get('query')
    if query:
        dashboard.table('Inventory query', f"Matched {query['matches']:,} paths; showing bounded samples.", ['Path', 'Type', 'Size'], [(row['path'], row['kind'], human(row['size'])) for row in query['samples']])
    dashboard.table('Scan coverage', 'Recorded attempts only; excluded and undiscovered entries are not estimated.', ['Metric', 'Value'], report.get('coverage', {}).items())
    dashboard.table('Runtime diagnostics', 'Peak RSS is process-wide on Linux.', ['Metric', 'Value'], report['runtime'].items())


def scan_coverage(data):
    errors = sum(data['distributions']['errors'].values())
    paths = data['counts'].get('observed_paths', 0)
    unique = data['unique_inodes']
    aliases = max(0, paths - unique)
    attempted = paths + errors
    return {
        'observed_paths': paths,
        'unique_inodes': unique,
        'additional_inode_names': aliases,
        'recorded_errors': errors,
        'skipped_mount_entries': data['skipped_mounts'],
        'observed_fraction_of_recorded_attempts': paths / attempted if attempted else None,
        'partial': bool(errors or data['interrupted']),
    }


if __name__ == '__main__':
    sys.exit(main())
