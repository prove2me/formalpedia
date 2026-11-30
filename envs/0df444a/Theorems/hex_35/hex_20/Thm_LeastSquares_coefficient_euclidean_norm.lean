-- Prove2me | Theorems.hex_35.hex_20.Thm_LeastSquares_coefficient_euclidean_norm
-- name    : LeastSquares.coefficient_euclidean_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:27.353341+00:00
-- url     : https://prove2.me/theorems/3520c777-0257-571f-950e-f29544a63e50
-- title:
--   Least Squares: coefficient euclidean norm
-- statement:
--   For g with ‖g‖_n = u, ‖(σ/n) g(x₁,...,xₙ)‖₂ = σu/√n.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L82-L100
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L82-L100

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.coefficient_euclidean_norm (hn : 0 < n) (σ u : ℝ) (hσ : 0 < σ)
    (g : X → ℝ) (x : Fin n → X) (hg : empiricalNorm n (fun i => g (x i)) = u) :
    Real.sqrt (∑ i, (σ / n * g (x i))^2) = σ * u / Real.sqrt n := by sorry
