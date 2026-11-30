-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise511.push_head_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:38:32.183132+00:00
-- url     : https://prove2.me/submissions/83281f0f-a189-4a07-bf95-45f35dad2ce7

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Theorems.hex_40.hex_9a.Thm_Scott1980_Neighborhood_Exercise511_fold_unfold
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.Exercise511
theorem _root_.solution (z : (iterSys V).Element) :
    (push V).toElementMap (pair ((head V).toElementMap z) ((tail V).toElementMap z)) = z := by
  rw [head, tail, toElementMap_comp, toElementMap_comp, toElementMap_proj₀, toElementMap_proj₁,
    pair_fst_snd, push, fold_unfold]
end Scott1980.Neighborhood.Exercise511
