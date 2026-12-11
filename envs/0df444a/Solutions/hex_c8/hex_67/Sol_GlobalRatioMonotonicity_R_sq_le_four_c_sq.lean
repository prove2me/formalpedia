-- Prove2me | solution 1 for GlobalRatioMonotonicity.R_sq_le_four_c_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:09:50.332985+00:00
-- url     : https://prove2.me/submissions/11b2abd4-488b-42ba-85a9-d2be3b702c65

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution {c2 P Q : Rat}
    (hc2 : 1 / 2 ≤ c2) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    4 * (c2 * (1 - P - Q) + P * Q) ≤ 4 * c2 := by
  nlinarith [mul_nonneg hP0 hQ0, mul_nonneg (sub_nonneg.2 hc2) hP0, mul_nonneg (sub_nonneg.2 hc2) hQ0, mul_nonneg hP0 (sub_nonneg.2 hQ1)]
