-- Prove2me | solution 1 for Scott1980.Neighborhood.isProjection_piD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:21.473879+00:00
-- url     : https://prove2.me/submissions/e7183e16-4d96-4158-85a0-5c081526cc5a

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_dc.hex_ef.Thm_Scott1980_Neighborhood_isRetraction_piD
import Theorems.hex_b0.hex_a4.Thm_Scott1980_Neighborhood_le_idMap_piD

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) : IsProjection (piD d) :=
  ⟨isRetraction_piD d, le_idMap_piD d⟩
end Scott1980.Neighborhood
