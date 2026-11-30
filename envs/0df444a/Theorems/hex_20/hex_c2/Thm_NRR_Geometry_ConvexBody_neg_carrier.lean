-- Prove2me | Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
-- name    : NRR.Geometry.ConvexBody.neg_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:43:47.729178+00:00
-- url     : https://prove2.me/theorems/20c2c608-898d-5e2a-99d6-2d216ae9cb04
-- title:
--   Convex Body: neg carrier
-- statement:
--   The Convex Body construction uses the neg carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L97-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L97-L98

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.neg_carrier (K : ConvexBody E) :
    (K.neg : Set E) = Neg.neg '' (K : Set E) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.neg_carrier
