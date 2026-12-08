-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.shiftMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.188795+00:00
-- url     : https://prove2.me/submissions/d33c7f57-9756-4dc9-be1d-e9237f59bcd3

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b : NNReal) : 0 ≤ a * b := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
