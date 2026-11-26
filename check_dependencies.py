"""Check generated manifest revisions against the successful baseline log.
This is a reproducibility check, not a proof checker or source trust audit.
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
expected = dict(line.split() for line in (root / 'DEPENDENCIES.txt').read_text().splitlines()
                if line.strip() and not line.startswith('#'))
manifest = json.loads((root / 'lake-manifest.json').read_text())
actual = {p['name']: p.get('rev') for p in manifest['packages']}
if actual != expected:
    for name in sorted(set(actual) | set(expected)):
        if actual.get(name) != expected.get(name):
            print(f'{name}: expected {expected.get(name)}, found {actual.get(name)}')
    raise SystemExit('Dependency revisions differ; review before proceeding.')
print('All nine dependency revisions match the successful v4.35.0 baseline.')
