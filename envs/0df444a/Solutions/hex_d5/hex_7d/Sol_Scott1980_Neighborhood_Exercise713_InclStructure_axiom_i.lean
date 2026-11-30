-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_i
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:48.229397+00:00
-- url     : https://prove2.me/submissions/ab538a7a-d455-49a7-afb8-76b68c86e20f

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
namespace Scott1980.Neighborhood.Exercise713.InclStructure
theorem _root_.solution (n : ℕ) : I.INCL n n := I.incl_refl n
end Scott1980.Neighborhood.Exercise713.InclStructure
