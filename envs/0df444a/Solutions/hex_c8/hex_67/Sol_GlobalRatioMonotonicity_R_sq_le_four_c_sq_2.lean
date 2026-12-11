-- Prove2me | solution 2 for GlobalRatioMonotonicity.R_sq_le_four_c_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:34:38.451277+00:00
-- url     : https://prove2.me/submissions/adf89d66-5fec-43f3-bbc6-9af06b32fafb

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {c2 P Q : Rat}
    (hc2 : 1 / 2 ≤ c2) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    4 * (c2 * (1 - P - Q) + P * Q) ≤ 4 * c2 := by
  have h1 : 0 ≤ (1 - P) * Q := Rat.mul_nonneg (by grind) hQ0
  have h2 : 0 ≤ (1 - Q) * P := Rat.mul_nonneg (by grind) hP0
  have hPQ : 2 * P * Q ≤ P + Q := by
    have h3 : 0 ≤ (1 - P) * Q + (1 - Q) * P := by grind
    grind
  have hmul : (1 / 2 : Rat) * (P + Q) ≤ c2 * (P + Q) := by
    have hdiff : 0 ≤ (c2 - 1 / 2) * (P + Q) := Rat.mul_nonneg (by grind) (by grind)
    grind
  grind
