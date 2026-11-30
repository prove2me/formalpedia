-- Prove2me | Theorems.hex_44.hex_58.Thm_LeastSquares_basic_inequality
-- name    : LeastSquares.basic_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:09.410803+00:00
-- url     : https://prove2.me/theorems/44589ddc-e84a-58f9-84e8-5c861078e88c
-- title:
--   Least Squares: basic inequality
-- statement:
--   Basic inequality: (1/2)‖Δ̂‖_n² ≤ (σ/n) Σᵢ wᵢΔ̂(xᵢ)
--   where Δ̂ = f̂ - f* is the estimation error.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/BasicInequality.lean#L29-L112
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/BasicInequality.lean#L29-L112

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.basic_inequality (hn : 0 < n)
    (M : RegressionModel n X) (F : Set (X → ℝ))
    (f_hat : X → ℝ) (w : Fin n → ℝ)
    (hf_hat : isLeastSquaresEstimator (M.response w) F M.x f_hat)
    (hf_star : M.f_star ∈ F) :
    (1 / 2) * (empiricalNorm n (fun i => f_hat (M.x i) - M.f_star (M.x i)))^2 ≤
      M.σ / n * ∑ i : Fin n, w i * (f_hat (M.x i) - M.f_star (M.x i)) := by sorry
