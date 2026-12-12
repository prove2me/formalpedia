-- Prove2me | Theorems.hex_2c.hex_1f.Thm_SubtractionSolitonCore_superlinear_poly_diff_horner
-- name    : SubtractionSolitonCore.superlinear_poly_diff_horner
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:52:18.025647+00:00
-- url     : https://prove2.me/theorems/2c1fbef8-da28-5825-b7b8-066bbb667d51
-- title:
--   Superlinear poly diff horner: Private polynomial difference identity for `k = t + 5`:
-- statement:
--   Private polynomial difference identity for `k = t + 5`:
--       `2 (2k³ - k² - 2k - 2)² - (2k² - k - 1)³ = 5554 + t(7224 + t(3528 + t(821 + t(92 + 4t))))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.superlinear_poly_diff_horner` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L424-L477

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.superlinear_poly_diff_horner (t : Int) :
    2 * (2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2) *
        (2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2) -
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) *
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) *
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) =
    5554 + t * (7224 + t * (3528 + t * (821 + t * (92 + t * 4)))) := by sorry
