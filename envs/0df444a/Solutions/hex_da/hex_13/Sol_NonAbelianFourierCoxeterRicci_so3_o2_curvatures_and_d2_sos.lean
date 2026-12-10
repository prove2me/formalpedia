-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.so3_o2_curvatures_and_d2_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:01:01.76866+00:00
-- url     : https://prove2.me/submissions/1a9c7e02-d25c-47f3-a5bd-25dc2f6a35e6

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991
import Theorems.hex_4d.hex_13.Thm_NonAbelianFourierCoxeterRicci_sq_nonneg

open NonAbelianFourierCoxeterRicci

theorem solution (z : Int) :
    (0 ≤ 8 * (z * z)) ∧
    (6 * 1 < 7) ∧ (7 * 2 < 3 * 6) ∧ (3 * 3 < 5 * 2) ∧ (5 < 2 * 3) := by
  refine ⟨by have h := sq_nonneg z; omega, by decide, by decide, by decide, by decide⟩
