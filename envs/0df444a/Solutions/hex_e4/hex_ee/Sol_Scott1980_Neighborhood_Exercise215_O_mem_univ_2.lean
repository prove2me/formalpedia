-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise215.O_mem_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:25:35.762491+00:00
-- url     : https://prove2.me/submissions/37205d7e-43e8-4199-a379-4c337669997d

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise215
theorem _root_.solution : O.mem (Set.univ : Set (Fin 1)) := Or.inl rfl
end Scott1980.Neighborhood.Exercise215
