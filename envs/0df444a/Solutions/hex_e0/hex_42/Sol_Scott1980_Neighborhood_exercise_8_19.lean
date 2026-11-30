-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise_8_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:31.20143+00:00
-- url     : https://prove2.me/submissions/901420cd-3808-4a22-95b4-6b0da6cc8eea

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_30.hex_9c.Thm_Scott1980_Neighborhood_prod_trianglelefteq_of
import Theorems.hex_91.hex_01.Thm_Scott1980_Neighborhood_sum_trianglelefteq_of
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
namespace Scott1980.Neighborhood
theorem _root_.solution {α : Type u} {E : NeighborhoodSystem α}
    (hE : ∀ X, E.mem X → X.Nonempty) (hT : TD ⊴ E) (hArrow : funSpace E E ⊴ E) :
    sum E E hE hE ⊴ E ∧ prod E E ⊴ E :=
  ⟨sum_trianglelefteq_of hE hT hArrow, prod_trianglelefteq_of hT hArrow⟩
end Scott1980.Neighborhood
