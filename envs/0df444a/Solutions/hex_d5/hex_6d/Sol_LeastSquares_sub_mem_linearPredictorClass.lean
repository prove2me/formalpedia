-- Prove2me | solution 1 for LeastSquares.sub_mem_linearPredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:56.918847+00:00
-- url     : https://prove2.me/submissions/71f3d4e9-a0a5-4ad5-8ebf-ef231e5ddd41

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Theorems.hex_ef.hex_3e.Thm_LeastSquares_add_mem_linearPredictorClass
import Theorems.hex_7e.hex_34.Thm_LeastSquares_neg_mem_linearPredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : f ∈ linearPredictorClass d) (hg : g ∈ linearPredictorClass d) :
    f - g ∈ linearPredictorClass d := by
  have hsub : f - g = f + (-g) := sub_eq_add_neg f g
  rw [hsub]
  exact add_mem_linearPredictorClass hf (neg_mem_linearPredictorClass hg)
end LeastSquares
