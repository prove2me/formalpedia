-- Prove2me | solution 1 for LeastSquares.shiftedClass_isStarShaped_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:37.156909+00:00
-- url     : https://prove2.me/submissions/c6c36fca-e5a5-4dd0-81bf-a0a8f95009b9

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Theorems.hex_c5.hex_e7.Thm_LeastSquares_linearPredictorClass_isStarShaped
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f_star : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    IsStarShaped (shiftedClass (linearPredictorClass d) f_star) := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  exact linearPredictorClass_isStarShaped
end LeastSquares
