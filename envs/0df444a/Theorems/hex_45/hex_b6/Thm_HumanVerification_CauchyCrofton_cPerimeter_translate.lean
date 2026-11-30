-- Prove2me | Theorems.hex_45.hex_b6.Thm_HumanVerification_CauchyCrofton_cPerimeter_translate
-- name    : HumanVerification.CauchyCrofton.cPerimeter_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:26:12.650064+00:00
-- url     : https://prove2.me/theorems/45b616d1-0bb6-5560-b9a6-f7ed61599778
-- title:
--   Cauchy Crofton: c Perimeter translate
-- statement:
--   Translation invariance of the Cauchy perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L56-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L56-L59

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Theorems.hex_c8.hex_e4.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_translate
import Theorems.hex_56.hex_48.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_translate

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cPerimeter_translate (K : Body) (a : Point2) :
    cPerimeter (K.translate a) = cPerimeter K := by sorry
