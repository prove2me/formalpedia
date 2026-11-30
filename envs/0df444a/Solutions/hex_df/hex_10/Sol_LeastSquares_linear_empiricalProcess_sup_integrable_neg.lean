-- Prove2me | solution 1 for LeastSquares.linear_empiricalProcess_sup_integrable_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:19.707762+00:00
-- url     : https://prove2.me/submissions/c415a94c-e7dd-46cf-92a6-dc281ca42993

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_0f.hex_be.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_of_transform

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      -empiricalProcess n x g w) (stdGaussianPi n) :=
  linear_empiricalProcess_sup_integrable_of_transform hn x hδ Neg.neg neg_zero neg_le_abs continuous_neg
end LeastSquares
