-- Prove2me | Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap
-- name    : LinearMap.rayleighQuotient_toContinuousLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:26.824607+00:00
-- url     : https://prove2.me/theorems/3c3dde20-aadd-5ced-a3a5-8bc83a97a3f7
-- title:
--   Linear Map: rayleigh Quotient to Continuous Linear Map
-- statement:
--   The linear-map Rayleigh quotient agrees with Mathlib's continuous-linear-map version.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L101-L104
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L101-L104

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.rayleighQuotient_toContinuousLinearMap [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) :
    LinearMap.rayleighQuotient T x = T.toContinuousLinearMap.rayleighQuotient x := by sorry
