-- Prove2me | Theorems.hex_41.hex_bd.Thm_HumanVerification_CauchyCrofton_hPerimeter_scalePos
-- name    : HumanVerification.CauchyCrofton.hPerimeter_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:29:26.633207+00:00
-- url     : https://prove2.me/theorems/41bd7f33-5e31-5aeb-8d6b-f1606172c315
-- title:
--   Cauchy Crofton: h Perimeter scale Pos
-- statement:
--   Dilation law for the Hausdorff perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L62-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L62-L72

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
import Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.hPerimeter_scalePos (K : Body) {r : ℝ} (hr : 0 < r) :
    hPerimeter (K.scalePos r hr) = ENNReal.ofReal r * hPerimeter K := by sorry
