-- Prove2me | Theorems.hex_42.hex_76.Thm_Submodule_starProjection_isSymmetricProjection
-- name    : Submodule.starProjection_isSymmetricProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:35.017708+00:00
-- url     : https://prove2.me/theorems/4276a10b-1c87-5d39-bbb5-ae50ba97e09b
-- title:
--   Submodule: star Projection is Symmetric Projection
-- statement:
--   Orthogonal projection onto a subspace, as an endomorphism, is a symmetric projection.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L698-L700
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L698-L700

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.starProjection_isSymmetricProjection :
    (U.starProjection : E →ₗ[𝕜] E).IsSymmetricProjection := by sorry
