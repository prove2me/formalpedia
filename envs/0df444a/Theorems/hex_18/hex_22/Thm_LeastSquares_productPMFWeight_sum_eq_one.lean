-- Prove2me | Theorems.hex_18.hex_22.Thm_LeastSquares_productPMFWeight_sum_eq_one
-- name    : LeastSquares.productPMFWeight_sum_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:57.587155+00:00
-- url     : https://prove2.me/theorems/1822d663-0543-5747-9515-847c960821ce
-- title:
--   Least Squares: product PMFWeight sum eq one
-- statement:
--   The product PMF weights sum to 1 (it's a valid PMF).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L407-L422
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L407-L422

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.productPMFWeight_sum_eq_one (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) (k : ℕ) :
    ∑ f : Fin k → Option (Fin d × Bool), productPMFWeight θ R hθ k f = 1 := by sorry
