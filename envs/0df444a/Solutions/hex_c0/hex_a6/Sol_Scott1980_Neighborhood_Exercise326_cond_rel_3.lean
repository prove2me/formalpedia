-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise326.cond_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:23:08.441325+00:00
-- url     : https://prove2.me/submissions/96e5eef7-cb72-4a37-8df3-a79600bce1f3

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold cond; try unfold rel; try unfold prod; first | tauto | simp_all | grind | aesop)
