-- Prove2me | Theorems.hex_13.hex_cc.Thm_NRR_Geometry_ConvexBody_neg_eq_imageLinearIsometryEquiv_neg
-- name    : NRR.Geometry.ConvexBody.neg_eq_imageLinearIsometryEquiv_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:45.412322+00:00
-- url     : https://prove2.me/theorems/13cc7b39-9dc9-4064-a00b-dbebc9e0aded
-- title:
--   Convex Body: neg eq image Linear Isometry Equiv neg
-- statement:
--   The Convex Body construction uses the neg eq image Linear Isometry Equiv neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L194-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L194-L198

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.neg_eq_imageLinearIsometryEquiv_neg (K : ConvexBody E) :
    K.neg = K.imageLinearIsometryEquiv (LinearIsometryEquiv.neg ℝ) := by sorry
