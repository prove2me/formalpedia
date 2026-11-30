-- Prove2me | Theorems.hex_25.hex_85.Thm_LinearMap_le_maxSingularQuotientOn_of_mem
-- name    : LinearMap.le_maxSingularQuotientOn_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:55.496456+00:00
-- url     : https://prove2.me/theorems/2585e1bf-c44e-5896-bd54-ac27d940a510
-- title:
--   Linear Map: le max Singular Quotient On of mem
-- statement:
--   The restricted singular-quotient supremum is bounded below by every nonzero vector in the subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L482-L485
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L482-L485

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.le_maxSingularQuotientOn_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    singularQuotient T x ≤ maxSingularQuotientOn T U := by sorry
