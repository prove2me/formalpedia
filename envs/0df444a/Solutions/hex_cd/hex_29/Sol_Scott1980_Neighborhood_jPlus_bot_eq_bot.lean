-- Prove2me | solution 1 for Scott1980.Neighborhood.jPlus_bot_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:43:41.362419+00:00
-- url     : https://prove2.me/submissions/737f5e9c-9815-4796-aeb1-6337baac1745

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_4c.hex_6a.Thm_Scott1980_Neighborhood_toElementMap_bot_eq_bot_of_comp_eq_idMap
import Theorems.hex_58.hex_88.Thm_Scott1980_Neighborhood_jPlus_comp_iPlus


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution :
    jPlus.toElementMap U.bot = (sum U U U_mem_nonempty U_mem_nonempty).bot :=
  toElementMap_bot_eq_bot_of_comp_eq_idMap jPlus_comp_iPlus
end Scott1980.Neighborhood
