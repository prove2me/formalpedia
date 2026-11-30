-- Prove2me | solution 1 for LeastSquares.l1LocalizedBall_subset_l1ShiftedClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:14.002151+00:00
-- url     : https://prove2.me/submissions/d4d7e0ee-5286-4308-96de-68cbbc6d6939

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (d : ℕ) (R δ : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x ⊆ l1ShiftedClass d R θ_star := fun _ hh => hh.1
end LeastSquares
