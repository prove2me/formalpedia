-- Prove2me | Theorems.hex_04.hex_2e.Thm_LeastSquares_mem_l1LocalizedBall_iff
-- name    : LeastSquares.mem_l1LocalizedBall_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:44.60405+00:00
-- url     : https://prove2.me/theorems/042eb6ef-afc2-58f9-a3e2-cc0ab39713ac
-- title:
--   Least Squares: mem l1 Localized Ball iff
-- statement:
--   Membership characterization: h ∈ B_n(δ) iff h ∈ H* and ‖h‖_n ≤ δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L68-L71
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L68-L71

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1LocalizedBall_iff {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {h : (EuclideanSpace ℝ (Fin d)) → ℝ} :
    h ∈ l1LocalizedBall d R δ θ_star x ↔
    h ∈ l1ShiftedClass d R θ_star ∧ empiricalNorm n (fun i => h (x i)) ≤ δ := by sorry
