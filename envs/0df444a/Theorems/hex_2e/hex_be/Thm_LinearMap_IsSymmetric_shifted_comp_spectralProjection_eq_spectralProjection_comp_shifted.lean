-- Prove2me | Theorems.hex_2e.hex_be.Thm_LinearMap_IsSymmetric_shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted
-- name    : LinearMap.IsSymmetric.shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:42.848435+00:00
-- url     : https://prove2.me/theorems/2ebe2863-52a3-54c0-9813-9c8d19e69928
-- title:
--   Is Symmetric: shifted comp spectral Projection eq spectral Projection comp shifted
-- statement:
--   A centered self-adjoint operator commutes with its spectral projections.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L208-L221
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L208-L221

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp
        (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) := by sorry
