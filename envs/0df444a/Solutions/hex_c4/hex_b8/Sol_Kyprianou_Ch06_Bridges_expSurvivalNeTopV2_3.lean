-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.expSurvivalNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:53.649931+00:00
-- url     : https://prove2.me/submissions/6d33ac2d-3d66-40d6-97ef-f44eda3c0698

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) ≠ ⊤ := by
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
