-- Prove2me | Theorems.hex_2e.hex_6d.Thm_LinearMap_bddAbove_range_singularQuotientOn
-- name    : LinearMap.bddAbove_range_singularQuotientOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:55.316863+00:00
-- url     : https://prove2.me/theorems/2e6dc3cf-ebb2-53dc-8d56-7e73e52860b7
-- title:
--   Linear Map: bdd Above range singular Quotient On
-- statement:
--   Singular quotients restricted to a subspace are bounded above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L458-L464
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L458-L464

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddAbove_range_singularQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => singularQuotient T x) := by sorry
