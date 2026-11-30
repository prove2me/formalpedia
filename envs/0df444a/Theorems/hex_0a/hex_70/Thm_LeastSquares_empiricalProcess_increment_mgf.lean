-- Prove2me | Theorems.hex_0a.hex_70.Thm_LeastSquares_empiricalProcess_increment_mgf
-- name    : LeastSquares.empiricalProcess_increment_mgf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:27.07672+00:00
-- url     : https://prove2.me/theorems/0a70dc3b-3cc0-52a3-80a4-79a5541179e1
-- title:
--   Least Squares: empirical Process increment mgf
-- statement:
--   MGF of the empirical process increment.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L99-L159
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L99-L159

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_increment_mgf (n : ℕ) [NeZero n] (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) =
    Real.exp (t^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / (2 * n)) := by sorry
