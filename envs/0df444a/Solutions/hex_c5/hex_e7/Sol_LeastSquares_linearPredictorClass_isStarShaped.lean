-- Prove2me | solution 1 for LeastSquares.linearPredictorClass_isStarShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:49:16.653891+00:00
-- url     : https://prove2.me/submissions/bf3b6dbb-c0e2-4362-a531-b6d5d4ab00a5

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Theorems.hex_cc.hex_88.Thm_LeastSquares_zero_mem_linearPredictorClass
import Theorems.hex_0d.hex_dd.Thm_LeastSquares_smul_mem_linearPredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution : IsStarShaped (linearPredictorClass d) := by
  constructor
  · exact zero_mem_linearPredictorClass
  · intro f hf α _ _
    exact smul_mem_linearPredictorClass hf
end LeastSquares
