-- Prove2me | Theorems.hex_1f.hex_b5.Thm_NRR_BodySpace_widthContinuousFamily
-- name    : NRR.BodySpace.widthContinuousFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:11.06423+00:00
-- url     : https://prove2.me/theorems/1fb5e531-7fb3-597d-8e46-05cc7e02815c
-- title:
--   Body Space: width Continuous Family
-- statement:
--   **Width continuous family for positive lower area.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L315-L320
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L315-L320

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.widthContinuousFamily
    (hA : 0 < A) :
    Geometry.ConvexBody.WidthContinuousFamily
      (fun C : BodySpace K A => C.toGeometryConvexBody hA) := by sorry
