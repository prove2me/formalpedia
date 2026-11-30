-- Prove2me | Theorems.hex_42.hex_90.Thm_LinearMap_IsSymmetric_abs_eigenvalues_sub_le_opNorm
-- name    : LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:45.48787+00:00
-- url     : https://prove2.me/theorems/429010d3-0f27-55c2-a1f5-51fe365487b6
-- title:
--   Is Symmetric: abs eigenvalues sub le op Norm
-- statement:
--   HDP Lemma 4.1.14, Weyl inequality for decreasingly ordered eigenvalues.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L868-L877
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L868-L877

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

theorem LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm {n : ℕ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    |hA.eigenvalues hn i - hB.eigenvalues hn i| ≤
      ‖(A - B).toContinuousLinearMap‖ := by sorry
