-- Prove2me | solution 1 for Scott1980.Neighborhood.trianglelefteq_prod_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:20.081289+00:00
-- url     : https://prove2.me/submissions/f9edf776-eab7-440d-8c83-68d7ad1ef4d2

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_1b.hex_a2.Thm_P2M_Scott1980_Neighborhood_proj__comp_embedFst_e24f9600eb9f
import Theorems.hex_0f.hex_5d.Thm_P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
namespace Scott1980.Neighborhood
theorem _root_.solution : A ⊴ prod A B :=
  trianglelefteq_of_projectionPair (embedFst A B) (proj₀ A B) (proj₀_comp_embedFst A B)
    (embedFst_comp_proj₀_le A B)
end Scott1980.Neighborhood
