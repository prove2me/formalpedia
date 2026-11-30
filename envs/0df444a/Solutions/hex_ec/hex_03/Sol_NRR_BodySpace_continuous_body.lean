-- Prove2me | solution 1 for NRR.BodySpace.continuous_body
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:45:07.262425+00:00
-- url     : https://prove2.me/submissions/9280272b-85a6-4d87-b1be-259cc28492df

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
namespace NRR.BodySpace
theorem _root_.solution :
    Continuous (BodySpace.body (K := K) (A := A)) :=
  continuous_subtype_val
end NRR.BodySpace
