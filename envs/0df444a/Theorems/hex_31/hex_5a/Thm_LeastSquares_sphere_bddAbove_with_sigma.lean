-- Prove2me | Theorems.hex_31.hex_5a.Thm_LeastSquares_sphere_bddAbove_with_sigma
-- name    : LeastSquares.sphere_bddAbove_with_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:41.728481+00:00
-- url     : https://prove2.me/theorems/315aea48-5d86-5194-8cbd-ec31c4570937
-- title:
--   Least Squares: sphere bdd Above with sigma
-- statement:
--   Convert ball boundedness with n⁻¹ to sphere boundedness with σ/n.
--       This is useful for applying Z_supremum_lipschitz when the hypothesis uses n⁻¹ without σ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L361-L382
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L361-L382

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.sphere_bddAbove_with_sigma {H : Set (X → ℝ)} {u σ : ℝ} {x : Fin n → X} (hσ : 0 < σ)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    ∀ w : Fin n → ℝ, BddAbove {y | ∃ g ∈ empiricalSphere n H u x,
        y = |σ / n * ∑ i, w i * g (x i)|} := by sorry
