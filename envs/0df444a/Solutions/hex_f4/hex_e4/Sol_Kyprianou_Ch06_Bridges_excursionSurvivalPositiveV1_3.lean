-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.excursionSurvivalPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:03.391578+00:00
-- url     : https://prove2.me/submissions/9a520622-6253-4bd5-963a-12b1cc873487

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
