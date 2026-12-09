-- Prove2me | Theorems.hex_1d.hex_3f.Thm_NDLSpread_circle_spread_sqrt2_bound
-- name    : NDLSpread.circle_spread_sqrt2_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:39.571689+00:00
-- url     : https://prove2.me/theorems/1d3fc7ee-0aab-59ca-a7ac-f63bfdbb67b6
-- title:
--   Circle spread sqrt2 bound: Theorem 7 (Metric Concentration Circle Spread Bound `sqrt(2)`):
-- statement:
--   Theorem 7 (Metric Concentration Circle Spread Bound `sqrt(2)`):
--   If `(a^2 + b^2) <= M^2`, then `(a + b)^2 <= 2 * M^2` (since `(a + b)^2 + (a - b)^2 = 2*(a^2 + b^2)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.circle_spread_sqrt2_bound` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L187-L201

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.circle_spread_sqrt2_bound (a b M : Int)
    (hcirc : a * a + b * b ≤ M * M) :
    (a + b) * (a + b) ≤ 2 * (M * M) := by sorry
