-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise326.cond_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:00.716719+00:00
-- url     : https://prove2.me/submissions/dea32438-a4be-4cf5-bf5b-99c2a8661f60

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*}
variable (V : NeighborhoodSystem α)
theorem solution {W : Set (Example12.Token ⊕ (α ⊕ α))} {Z : Set α} :
    (cond V).rel W Z ↔ (prod TD (prod V V)).mem W ∧ V.mem Z ∧ condGuard V W Z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
