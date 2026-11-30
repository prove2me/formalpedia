-- Prove2me | Theorems.hex_15.hex_ac.Thm_LinearMap_IsSymmetric_shifted_apply_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.shifted_apply_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:36.635844+00:00
-- url     : https://prove2.me/theorems/15acb96b-e8b9-4532-9a5b-7be5ab7496a4
-- title:
--   Is Symmetric: shifted apply mem spectral Subspace
-- statement:
--   A centered self-adjoint operator preserves each spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L533-L539
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L533-L539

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

theorem LinearMap.IsSymmetric.shifted_apply_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x ∈
      hA.spectralSubspace hn I := by sorry
