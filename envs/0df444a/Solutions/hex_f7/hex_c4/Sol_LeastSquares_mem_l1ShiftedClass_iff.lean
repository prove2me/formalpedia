-- Prove2me | solution 1 for LeastSquares.mem_l1ShiftedClass_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:25.866568+00:00
-- url     : https://prove2.me/submissions/18a2ed71-4f35-4f28-bbe8-0566362a8a2b

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} :
    h ∈ l1ShiftedClass d R θ_star ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
      h = fun x => @inner ℝ _ _ (θ - θ_star) x := by
  rfl
end LeastSquares
