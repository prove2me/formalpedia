-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.excursionSurvivalPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:46.249479+00:00
-- url     : https://prove2.me/submissions/6c7145dc-1b0f-4ecf-8b22-fce6082971dd

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (q : Real) (s : NNReal) : 0 < ENNReal.ofReal (Real.exp (-q * (s : Real))) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
