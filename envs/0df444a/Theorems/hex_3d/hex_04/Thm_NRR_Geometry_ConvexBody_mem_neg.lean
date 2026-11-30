-- Prove2me | Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
-- name    : NRR.Geometry.ConvexBody.mem_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:44:11.515579+00:00
-- url     : https://prove2.me/theorems/3d04a8b0-5e15-538b-9fcd-450827486ad3
-- title:
--   Convex Body: mem neg
-- statement:
--   The Convex Body construction uses the mem neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L100-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L100-L107

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.mem_neg (K : ConvexBody E) (x : E) :
    x ∈ (K.neg : Set E) ↔ -x ∈ (K : Set E) := by sorry
