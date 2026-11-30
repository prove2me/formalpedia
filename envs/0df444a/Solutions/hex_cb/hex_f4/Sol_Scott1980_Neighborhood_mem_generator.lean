-- Prove2me | solution 1 for Scott1980.Neighborhood.mem_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:33:13.542136+00:00
-- url     : https://prove2.me/submissions/39d9383c-21c3-4d60-96c6-611b3d2bc057

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {i n : ℕ} : n ∈ generator i ↔ n.testBit i = true := Iff.rfl
end Scott1980.Neighborhood
