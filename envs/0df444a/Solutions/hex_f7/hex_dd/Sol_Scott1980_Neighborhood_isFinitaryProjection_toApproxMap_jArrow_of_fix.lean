-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_toApproxMap_jArrow_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:18:03.037126+00:00
-- url     : https://prove2.me/submissions/c7afb19b-87ba-4d27-9106-104ac393b0f6

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_b8.hex_6c.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_sub_eq_self


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {w : U.Element}
    (hw : subU.toElementMap w = w) :
    IsFinitaryProjection (toApproxMap (jArrow.toElementMap w)) := by
  apply isFinitaryProjection_of_sub_eq_self
  have hfix := subApprox_fix_of_subU_fix hw
  have hstep := congrArg toApproxMap hfix
  rwa [Sub8_6.toElementMap_subApprox, Sub8_6.toApproxMap_subFilter] at hstep
end Scott1980.Neighborhood
