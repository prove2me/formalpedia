-- Prove2me | Theorems.hex_02.hex_58.Thm_LeastSquares_l1EmpiricalImage_subset_closedBall
-- name    : LeastSquares.l1EmpiricalImage_subset_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:04.323154+00:00
-- url     : https://prove2.me/theorems/02587d48-5225-517a-ac25-5f83e8b82fd1
-- title:
--   Least Squares: l1 Empirical Image subset closed Ball
-- statement:
--   The empirical image of l1LocalizedBall is contained in a closed ball of radius δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1052-L1056
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1052-L1056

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

theorem LeastSquares.l1EmpiricalImage_subset_closedBall {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x) ⊆
    Metric.closedBall (0 : EmpiricalSpace n) δ := by sorry
