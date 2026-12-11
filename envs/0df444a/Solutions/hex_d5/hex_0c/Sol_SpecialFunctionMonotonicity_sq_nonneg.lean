-- Prove2me | solution 1 for SpecialFunctionMonotonicity.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:59:09.234285+00:00
-- url     : https://prove2.me/submissions/1587945f-3901-4bea-9546-5d02f50c480a

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega
