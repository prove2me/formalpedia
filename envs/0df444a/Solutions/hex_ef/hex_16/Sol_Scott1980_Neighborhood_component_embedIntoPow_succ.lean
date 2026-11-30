-- Prove2me | solution 1 for Scott1980.Neighborhood.component_embedIntoPow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:28.695446+00:00
-- url     : https://prove2.me/submissions/efba3b74-433b-4630-b47e-dc0dbd1c2fb8

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Theorems.hex_39.hex_2f.Thm_Scott1980_Neighborhood_toElementMap_embedIntoPow
import Theorems.hex_06.hex_ce.Thm_Scott1980_Neighborhood_Exercise511_component_tail
import Theorems.hex_8b.hex_2e.Thm_Scott1980_Neighborhood_Exercise511_tail_push


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution (x : V.Element) (n : ℕ) :
    component ((embedIntoPow V).toElementMap x) (n + 1) = V.bot := by
  rw [toElementMap_embedIntoPow, ← component_tail, tail_push, Exercise618.component_bot]
end Scott1980.Neighborhood
