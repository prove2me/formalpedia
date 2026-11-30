-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.reconstruct_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:00:12.269351+00:00
-- url     : https://prove2.me/submissions/bb33f264-2280-4d87-bbd4-70eb7a4d921a

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise713
theorem _root_.solution (P : ComputablePresentation V) : reconstruct P ≅ᴰ V :=
  ⟨(reconIso P).symm⟩
end Scott1980.Neighborhood.Exercise713
