-- Prove2me | Theorems.hex_1a.hex_99.Thm_LinearMap_rayleighQuotient_sub
-- name    : LinearMap.rayleighQuotient_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:27.099158+00:00
-- url     : https://prove2.me/theorems/1a991ee5-81bf-5073-882a-2757123b0441
-- title:
--   Linear Map: rayleigh Quotient sub
-- statement:
--   Rayleigh quotients are linear in the operator argument.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L54-L58
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L54-L58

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

theorem LinearMap.rayleighQuotient_sub (A B : E →ₗ[𝕜] E) (x : E) :
    rayleighQuotient (A - B) x =
      rayleighQuotient A x - rayleighQuotient B x := by sorry
