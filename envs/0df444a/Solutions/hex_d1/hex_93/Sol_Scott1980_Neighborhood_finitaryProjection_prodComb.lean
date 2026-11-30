-- Prove2me | solution 1 for Scott1980.Neighborhood.finitaryProjection_prodComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:16.62431+00:00
-- url     : https://prove2.me/submissions/d38422e8-fb67-451e-adab-81a25f189689

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_e1.hex_9a.Thm_Scott1980_Neighborhood_finitary_prodComb
import Theorems.hex_97.hex_b5.Thm_Scott1980_Neighborhood_isProjection_prodComb


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)
namespace Scott1980.Neighborhood
theorem _root_.solution (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (prodComb a b) :=
  ⟨isProjection_prodComb ha.1 hb.1, finitary_prodComb a b ha hb⟩
end Scott1980.Neighborhood
