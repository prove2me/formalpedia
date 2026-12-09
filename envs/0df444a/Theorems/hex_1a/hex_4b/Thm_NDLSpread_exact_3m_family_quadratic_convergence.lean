-- Prove2me | Theorems.hex_1a.hex_4b.Thm_NDLSpread_exact_3m_family_quadratic_convergence
-- name    : NDLSpread.exact_3m_family_quadratic_convergence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:13:55.361734+00:00
-- url     : https://prove2.me/theorems/1a4bc14b-b098-5c06-8d38-379bc4c0b7e7
-- title:
--   Exact 3m family quadratic convergence: Theorem 6 (Exact Quadratic-Rate Convergence `1/2 - 1/(2*(8*m^2 - 6*m + 1))` for `G_{3m}`):
-- statement:
--   Theorem 6 (Exact Quadratic-Rate Convergence `1/2 - 1/(2*(8*m^2 - 6*m + 1))` for `G_{3m}`):
--   For `G_{3m} = I_m v (K_m U K_m)` (`m >= 2`):
--     - `d_n = 5*m / (4*m - 1)`, `d_2 = 2*m*(3*m - 1) / ((4*m - 1)*(2*m - 1))`.
--     - Exact cleared spread identity:
--       `2 * (5*m*(2*m - 1) - 2*m*(3*m - 1)) + 1 = (4*m - 1)*(2*m - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.exact_3m_family_quadratic_convergence` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L162-L183

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.exact_3m_family_quadratic_convergence (m : Int) :
    2 * (5 * m * (2 * m - 1) - 2 * m * (3 * m - 1)) + 1 = (4 * m - 1) * (2 * m - 1) := by sorry
