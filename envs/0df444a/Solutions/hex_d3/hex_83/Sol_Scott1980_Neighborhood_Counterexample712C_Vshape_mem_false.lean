-- Prove2me | solution 1 for Scott1980.Neighborhood.Counterexample712C.Vshape_mem_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:16.516537+00:00
-- url     : https://prove2.me/submissions/cc6bb51b-15c6-43ba-8bb1-3c4e7b015a97

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}
namespace Scott1980.Neighborhood.Counterexample712C
theorem _root_.solution : Vshape.mem {false} := Or.inr (Or.inr rfl)
end Scott1980.Neighborhood.Counterexample712C
