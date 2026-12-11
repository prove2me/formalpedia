-- Prove2me | solution 1 for GlobalRatioMonotonicity.riccati_amos_calibration
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:25.794672+00:00
-- url     : https://prove2.me/submissions/8d04ffab-c072-4cc8-8f65-a3d018a05a21

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Mathlib.Tactic

open GlobalRatioMonotonicity


theorem solution {U a x : Rat} (hU : U ≠ 0) (hx : x ≠ 0)
    (hquad : x * U * U + 2 * a * U - x = 0) :
    U⁻¹ - U = 2 * a / x := by 
  field_simp
  linear_combination (-1:Rat) * hquad
