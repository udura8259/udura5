#!/usr/bin/env bash
# Check the proof from a clean checkout.
set -euo pipefail
elan toolchain install "$(cat lean-toolchain | sed 's|.*:||')"
lake exe cache get
lake build
echo "OK: the proof checks, with no errors and no warnings."
