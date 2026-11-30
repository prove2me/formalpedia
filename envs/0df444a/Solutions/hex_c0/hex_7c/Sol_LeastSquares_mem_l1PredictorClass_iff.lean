-- Prove2me | solution 1 for LeastSquares.mem_l1PredictorClass_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:56.547151+00:00
-- url     : https://prove2.me/submissions/c22be28c-9bb8-4b60-a09d-7a1d0e091807

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} :
    f ∈ l1PredictorClass d R ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ f = fun x => @inner ℝ _ _ θ x := by
  rfl
end LeastSquares
