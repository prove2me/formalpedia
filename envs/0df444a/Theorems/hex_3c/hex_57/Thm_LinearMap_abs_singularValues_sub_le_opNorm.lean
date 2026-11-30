-- Prove2me | Theorems.hex_3c.hex_57.Thm_LinearMap_abs_singularValues_sub_le_opNorm
-- name    : LinearMap.abs_singularValues_sub_le_opNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:13.647523+00:00
-- url     : https://prove2.me/theorems/3c5739e4-1aa0-5c6c-b0e9-981ccca59920
-- title:
--   Linear Map: abs singular Values sub le op Norm
-- statement:
--   HDP Lemma 4.1.14, Weyl inequality for decreasingly ordered singular values.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1061-L1069
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1061-L1069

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

theorem LinearMap.abs_singularValues_sub_le_opNorm
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    |A.singularValues i - B.singularValues i| ≤ ‖(A - B).toContinuousLinearMap‖ := by sorry
