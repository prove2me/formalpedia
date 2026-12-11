-- Prove2me | solution 2 for GlobalRatioMonotonicity.fluctuation_F_bracket_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:35:11.414667+00:00
-- url     : https://prove2.me/submissions/1647cef9-bea6-443e-96a1-e342259490ad

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {C P Q : Rat}
    (hC1 : -1 ≤ C) (hC2 : C ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    (-3 : Rat) ≤ (2 * C + 1 - 2 * C * P - C * Q + 2 * P * Q - P - 2 * Q) ∧
    (2 * C + 1 - 2 * C * P - C * Q + 2 * P * Q - P - 2 * Q) ≤ 3 := by
  have h1a : 0 ≤ (1 - P) * (2 * Q) := Rat.mul_nonneg (by grind) (by grind)
  have h1b : 0 ≤ (1 - P) * (2 - 2 * Q) := Rat.mul_nonneg (by grind) (by grind)
  have h2a : 0 ≤ (1 + C) * (2 - 2 * P - Q + 1) := Rat.mul_nonneg (by grind) (by grind)
  have h2b : 0 ≤ (1 - C) * (2 - 2 * P - Q + 1) := Rat.mul_nonneg (by grind) (by grind)
  have h3a : 0 ≤ (1 + C) * (2 - (2 - 2 * P - Q)) := Rat.mul_nonneg (by grind) (by grind)
  have h3b : 0 ≤ (1 - C) * (2 - (2 - 2 * P - Q)) := Rat.mul_nonneg (by grind) (by grind)
  constructor <;> grind
