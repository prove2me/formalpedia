-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.mem_fixElement
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:22.679347+00:00
-- url     : https://prove2.me/submissions/6127fcab-ee6a-45f0-9b6a-856a657d67e0

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
theorem solution (f : ApproximableMap V V) {X : Set α} :
    f.fixElement.mem X ↔ ∃ n, (f.iterMap n).rel V.master X := by 
  exact Iff.rfl
