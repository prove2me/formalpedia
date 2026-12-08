-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.realExpPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.974053+00:00
-- url     : https://prove2.me/submissions/de89b9b8-9f9f-45de-809b-9b205c91fdf8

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
