-- Prove2me | Theorems.hex_1e.hex_4d.Thm_LinearMap_minSingularQuotientOn_top
-- name    : LinearMap.minSingularQuotientOn_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:02.602088+00:00
-- url     : https://prove2.me/theorems/1e4dbdfa-536c-5541-8fc3-7c5b413a13cc
-- title:
--   Linear Map: min Singular Quotient On top
-- statement:
--   On the full subspace, the subspace infimum is the global singular-quotient infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L524-L540
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L524-L540

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minSingularQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    minSingularQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
