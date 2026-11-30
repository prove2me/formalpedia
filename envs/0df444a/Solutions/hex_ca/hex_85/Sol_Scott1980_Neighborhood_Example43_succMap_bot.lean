-- Prove2me | solution 1 for Scott1980.Neighborhood.Example43.succMap_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:52:18.694638+00:00
-- url     : https://prove2.me/submissions/6b4cd3d7-5e9d-4bbd-bd89-afd73ad5bce0

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Theorems.hex_88.hex_f9.Thm_Scott1980_Neighborhood_Example43_constLiftN_bot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Example43
theorem _root_.solution : succMap.toElementMap N.bot = N.bot :=
  constLiftN_bot N (fun n => natElem (n + 1))
end Scott1980.Neighborhood.Example43
