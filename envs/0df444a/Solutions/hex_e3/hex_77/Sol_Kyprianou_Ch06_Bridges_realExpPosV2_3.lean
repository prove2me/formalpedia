-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.realExpPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.223462+00:00
-- url     : https://prove2.me/submissions/dc8321c8-0807-4e26-92e6-c08acdd1c0ef

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution (x : Real) : 0 < Real.exp x := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
