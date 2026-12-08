-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:40.675271+00:00
-- url     : https://prove2.me/submissions/db3fcca7-57e2-47aa-88e6-9a7faa4451a5

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal
theorem solution (x : Real) : ENNReal.ofReal (Real.exp x) ≠ ⊤ := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
