-- Prove2me | solution 1 for Scott1980.Neighborhood.D_trianglelefteq_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:45.007136+00:00
-- url     : https://prove2.me/submissions/32848469-18cc-4bac-a40b-19b0339512ac

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_d5.hex_1b.Thm_Scott1980_Neighborhood_trianglelefteq_prod_fst
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : D ⊴ prod D D := trianglelefteq_prod_fst D D
end Scott1980.Neighborhood
