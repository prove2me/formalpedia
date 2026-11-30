-- Prove2me | solution 1 for Scott1980.Neighborhood.finitary_arrowComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:50.185399+00:00
-- url     : https://prove2.me/submissions/0ec9ba74-e12c-439c-9b1c-c4a7f3e82373

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_e5.hex_7b.Thm_Scott1980_Neighborhood_isFinitary_of_projectionPair
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)
namespace Scott1980.Neighborhood
theorem _root_.solution (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitary (arrowComb a b) :=
  isFinitary_of_projectionPair (IArrowComb a b) (JArrowComb a b) (JArrowComb_comp_IArrowComb a b)
    (IArrowComb_comp_JArrowComb a b ha hb).symm
end Scott1980.Neighborhood
