-- Prove2me | solution 2 for Scott1980.Neighborhood.iter_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:36.882134+00:00
-- url     : https://prove2.me/submissions/820ace1b-b534-42bb-b6ed-0a6170875f0c

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) : iterSys V ≅ᴰ prod V (iterSys V) :=
  ⟨iterProdIso V⟩
end Scott1980.Neighborhood
