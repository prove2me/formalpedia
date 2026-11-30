-- Prove2me | Theorems.hex_32.hex_07.Thm_LinearMap_bddBelow_range_rayleighQuotientOn
-- name    : LinearMap.bddBelow_range_rayleighQuotientOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:50.618017+00:00
-- url     : https://prove2.me/theorems/320796f9-0cea-5af0-bae2-82c7b51877db
-- title:
--   Linear Map: bdd Below range rayleigh Quotient On
-- statement:
--   Rayleigh quotients restricted to a subspace are bounded below.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L154-L160
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L154-L160

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddBelow_range_rayleighQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) :
    BddBelow (Set.range fun x : { x : U // (x : E) ≠ 0 } => rayleighQuotient T x) := by sorry
