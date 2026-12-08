-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.789187+00:00
-- url     : https://prove2.me/submissions/d054188f-0ab4-4d45-9c81-7c1a1fe354d7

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
