-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_decode_subU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:45.395651+00:00
-- url     : https://prove2.me/submissions/405a5ccc-7b13-40a7-a592-9ca692685429

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_f7.hex_dd.Thm_Scott1980_Neighborhood_isFinitaryProjection_toApproxMap_jArrow_of_fix
import Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (z : U.Element) :
    IsFinitaryProjection (toApproxMap (jArrow.toElementMap (subU.toElementMap z))) :=
  isFinitaryProjection_toApproxMap_jArrow_of_fix
    (toElementMap_idem_of_isRetraction isProjection_subU.1 z)
end Scott1980.Neighborhood
