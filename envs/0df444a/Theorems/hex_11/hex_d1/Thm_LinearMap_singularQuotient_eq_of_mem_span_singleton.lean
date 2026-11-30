-- Prove2me | Theorems.hex_11.hex_d1.Thm_LinearMap_singularQuotient_eq_of_mem_span_singleton
-- name    : LinearMap.singularQuotient_eq_of_mem_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:19.809104+00:00
-- url     : https://prove2.me/theorems/11d18d04-7296-5ce7-bfc2-769649ea6ca3
-- title:
--   Linear Map: singular Quotient eq of mem span singleton
-- statement:
--   On a nonzero line, every nonzero vector has the same singular quotient as the generator.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L488-L495
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L488-L495

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularQuotient_eq_of_mem_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    singularQuotient T y = singularQuotient T x := by sorry
