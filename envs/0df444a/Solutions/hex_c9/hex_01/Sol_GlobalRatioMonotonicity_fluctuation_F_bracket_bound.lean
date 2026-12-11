-- Prove2me | solution 1 for GlobalRatioMonotonicity.fluctuation_F_bracket_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:24:07.086415+00:00
-- url     : https://prove2.me/submissions/dcb79c0c-c390-4c07-9e96-9e4031ca7808

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {C P Q : Rat}
    (hC1 : -1 ≤ C) (hC2 : C ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    (-3 : Rat) ≤ (2 * C + 1 - 2 * C * P - C * Q + 2 * P * Q - P - 2 * Q) ∧
    (2 * C + 1 - 2 * C * P - C * Q + 2 * P * Q - P - 2 * Q) ≤ 3 := by
  constructor <;> nlinarith [mul_nonneg hP0 hQ0, mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hQ1),
    mul_nonneg (sub_nonneg.2 hC1) hP0, mul_nonneg (sub_nonneg.2 hC2) hP0,
    mul_nonneg (sub_nonneg.2 hC1) hQ0, mul_nonneg (sub_nonneg.2 hC2) hQ0,
    mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hP1), mul_nonneg (sub_nonneg.2 hC2) (sub_nonneg.2 hP1),
    mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hQ1), mul_nonneg (sub_nonneg.2 hC2) (sub_nonneg.2 hQ1),
    mul_nonneg hP0 (sub_nonneg.2 hQ1), mul_nonneg hQ0 (sub_nonneg.2 hP1)]
