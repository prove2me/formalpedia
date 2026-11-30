-- Prove2me | Theorems.hex_0f.hex_ea.Thm_LinearMap_maxSingularQuotientOn_span_singleton
-- name    : LinearMap.maxSingularQuotientOn_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:00.559918+00:00
-- url     : https://prove2.me/theorems/0fea8162-2efc-506d-a0a4-180f12d4d855
-- title:
--   Linear Map: max Singular Quotient On span singleton
-- statement:
--   The maximum singular quotient over a nonzero line is the generator's singular quotient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L511-L521
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L511-L521

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.maxSingularQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x : E} (hx : x ≠ 0) :
    maxSingularQuotientOn T (𝕜 ∙ x) = singularQuotient T x := by sorry
