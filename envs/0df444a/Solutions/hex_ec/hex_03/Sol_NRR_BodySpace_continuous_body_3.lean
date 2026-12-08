-- Prove2me | solution 3 for NRR.BodySpace.continuous_body
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:12.135093+00:00
-- url     : https://prove2.me/submissions/55cef5c4-a2fe-45c6-9f9a-a6c96f480a31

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
theorem solution :
    Continuous (BodySpace.body (K := K) (A := A)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
