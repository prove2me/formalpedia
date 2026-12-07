-- Prove2me | solution 2 for NRR.BodySpace.continuous_body
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:08.895702+00:00
-- url     : https://prove2.me/submissions/070a0bc5-0966-47b5-a843-076c03be1e15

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
