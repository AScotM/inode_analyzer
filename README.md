# Inode Analyzer 4.0

Linux filesystem forensics, GPL-3.0-only. Python 3.9+ on Linux. No mandatory third-party packages. Optional `rich` and `matplotlib` provide terminal tables and PNG reports.

## Quick start

```sh
python3 main.py /var --deep --inventory --mount-info
python3 main.py /var --security --section forensics
python3 main.py /home --duplicates --low-impact
python3 main.py /var --xattrs --extent-probe --section forensics
python3 main.py /var --query '*.log' --min-size 1048576 --section forensics
python3 main.py /var --inventory --json baseline.json
python3 main.py /var --inventory --compare baseline.json
python3 main.py /var --inventory --csv inventory.csv
python3 main.py /var --plot report.png
```

Use `--help` for all options. `--one-filesystem` restricts traversal by device, not mount ID. `--exclude` accepts repeated glob patterns. `--max-depth 0` inspects only the root. `--deep` enables metadata worker batches; `--threads` controls concurrency. `--low-impact` limits workers and introduces short delays. `--compact` reduces legacy report sections. `--no-rich` uses plain output. `--quiet` suppresses reports, not exports.

## Accounting and forensics

Path counts and unique inode counts differ. Unique identity is `(st_dev, st_ino)`. Allocated bytes are `st_blocks * 512`, not guaranteed exclusive physical usage on compressed or reflink filesystems. Directory rankings use recursive regular path bytes and may count hard links more than once. SHA-256 duplicate groups compare distinct inodes and do not imply reclaimable physical space.

The forensic section adds inode pressure thresholds (`--inode-warning`, `--inode-critical`), hard-link coverage, runtime resource metrics and recorded scan coverage. With inventory enabled it adds allocation statistics, approximate percentile ranges, ownership resolution and permission findings. `--mount-info` parses the current Linux mount namespace. `--xattrs` collects attribute names and SELinux labels only. `--extent-probe` samples sparse candidates using SEEK_DATA/SEEK_HOLE, bounded by `--samples` and `--max-probe-ranges` (maximum 4096 ranges per file). These ranges are logical filesystem observations, not physical block maps. Query patterns match full inventory paths. Query, security, xattr, extent and CSV options enable inventory automatically.

## Snapshots and limitations

JSON schema 3 is retained; new forensic fields are additive. `--save-state` and `--load-state` save and load reports, not resumable traversal checkpoints. Comparisons require matching roots and scan options. Inventory comparisons describe metadata changes, not content changes. A live filesystem can change during scanning. Permission findings are not confirmed vulnerabilities. Hashing reads file contents and can affect access times; no scanned files are deliberately modified. Explicit exports write files. Do not treat scans of hostile, concurrently changing directory trees as race-proof. Memory grows with unique inodes and optional inventory. Attribute and extent failures are separately reported. The exit status is 130 for interruption, 1 for recorded traversal/hash failures, 2 for fatal errors, otherwise 0; optional forensic probe failures do not necessarily change it.

## Validation

Syntax compilation and a temporary fixture with duplicate content, hard links, a sparse file and a symlink cycle were tested on Linux. JSON and CSV exports and plain forensic rendering were exercised. Production-scale performance, Rich rendering and SELinux-enabled hosts have not been validated in this release.

## Compact presentation

Use `python3 main.py /var --compact` for the short dashboard. Use `--section forensics` to explicitly include forensic details. Plain output wraps long paths into aligned columns; Rich is optional.
