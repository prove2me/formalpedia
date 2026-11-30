-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise215.botElt_le_topElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:25:36.634126+00:00
-- url     : https://prove2.me/submissions/80407e07-eda6-461e-a727-944b95cd8afb

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise215
theorem _root_.solution : botElt ≤ topElt := O.bot_le _
end Scott1980.Neighborhood.Exercise215
