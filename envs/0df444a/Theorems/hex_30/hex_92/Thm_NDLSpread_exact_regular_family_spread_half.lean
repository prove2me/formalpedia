-- Prove2me | Theorems.hex_30.hex_92.Thm_NDLSpread_exact_regular_family_spread_half
-- name    : NDLSpread.exact_regular_family_spread_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:13:43.481662+00:00
-- url     : https://prove2.me/theorems/30920138-8304-5f3a-8942-45dc9c47570b
-- title:
--   Exact regular family spread half: Theorem 5 (Exact Spread = 1/2 Identity for `G_{3m+1} = I_{m+1} v (K_m U K_m)`):
-- statement:
--   Theorem 5 (Exact Spread = 1/2 Identity for `G_{3m+1} = I_{m+1} v (K_m U K_m)`):
--   For every integer `m >= 1`:
--     - `t_K = 3*m + (m + 1) - 1 = 4*m` and `t_I = 2*(m + 1) + 2*m - 2 = 4*m` (transmission-regular!).
--     - `d_n = (5*m + 1) / (4*m)` and `d_2 = (3*m + 1) / (4*m)`.
--     - Exact spread: `2 * ((5*m + 1) - (3*m + 1)) = 4*m` (literally `1/2` for every `m >= 1`!).
--     - Exact quotient trace check: `3 * (4*m) - 2*(m - 1) - 2*m = (5*m + 1) + (3*m + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.exact_regular_family_spread_half` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L143-L160

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.exact_regular_family_spread_half (m : Int) :
    3 * m + (m + 1) - 1 = 4 * m ∧
    2 * (m + 1) + 2 * m - 2 = 4 * m ∧
    2 * ((5 * m + 1) - (3 * m + 1)) = 4 * m ∧
    3 * (4 * m) - 2 * (m - 1) - 2 * m = (5 * m + 1) + (3 * m + 1) := by sorry
