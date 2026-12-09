-- Prove2me | Theorems.hex_44.hex_c3.Thm_NDLSpread_kumar_patra_circle_spread_bound
-- name    : NDLSpread.kumar_patra_circle_spread_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:45.137246+00:00
-- url     : https://prove2.me/theorems/44c3ab64-23bc-5333-a90e-66591ff4127b
-- title:
--   Kumar patra circle spread bound: Theorem 8 (Shattered Global Graph Spread Bound `(1 + 2*sqrt(2))/3 < 4/3`):
-- statement:
--   Theorem 8 (Shattered Global Graph Spread Bound `(1 + 2*sqrt(2))/3 < 4/3`):
--   Under the circle constraint `a^2 + b^2 <= M^2` and Kumar-Patra gap `3 * a <= M` (`a = 1 - d2 <= 1/3`),
--   for `a >= 0, b >= 0`:
--     `9 * (a + b) <= 3 * M + 6 * b` and `9 * b^2 <= 8 * M^2` whenever `3 * a = M`, and in general
--     maximizing `a + b` over `0 <= 3*a <= M, a^2 + b^2 <= M^2` gives `3 * (a + b) <= M + 2 * sqrt(2) * M`,
--     formalized in exact cleared polynomial form:
--     for all `a, b, M` with `0 <= a`, `0 <= b`, `3 * a <= M`, `a^2 + b^2 <= M^2`,
--     `9 * (a + b - M / 3)` satisfies `(3*(a + b) - M)^2 <= 8 * M^2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.kumar_patra_circle_spread_bound` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L203-L296

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.kumar_patra_circle_spread_bound (a b M : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hM : 0 ≤ M)
    (hkp : 3 * a ≤ M) (hcirc : a * a + b * b ≤ M * M) :
    (3 * (a + b) - M) * (3 * (a + b) - M) ≤ 8 * (M * M) := by sorry
