-- Prove2me | Theorems.hex_18.hex_c0.Thm_NRR_BodySpace_continuous_toGeometryConvexBody
-- name    : NRR.BodySpace.continuous_toGeometryConvexBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:43:24.204302+00:00
-- url     : https://prove2.me/theorems/18c00108-6a6c-5d0c-a628-6859b4f55ed6
-- title:
--   Body Space: continuous to Geometry Convex Body
-- statement:
--   **Continuity of the solid bridge.** The map sending an element of `BodySpace K A` to its solid
--   geometry body is continuous for the induced Hausdorff topology on `Geometry.ConvexBody Plane`.
--   By `continuous_induced_rng` it suffices to be continuous after the named forgetful map
--   `Geometry.ConvexBody.toMathlib`, and the resulting composite is the continuous projection to the
--   underlying root Mathlib body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L114-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L114-L125

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.continuous_toGeometryConvexBody
    (hA : 0 < A) :
    Continuous fun C : BodySpace K A =>
      C.toGeometryConvexBody hA := by sorry
