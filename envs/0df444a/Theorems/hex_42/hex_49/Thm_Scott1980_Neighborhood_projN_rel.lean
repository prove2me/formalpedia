-- Prove2me | Theorems.hex_42.hex_49.Thm_Scott1980_Neighborhood_projN_rel
-- name    : Scott1980.Neighborhood.projN_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:09:23.281869+00:00
-- url     : https://prove2.me/theorems/424928e3-8fe5-5cd1-a6f0-60b6027265bc
-- title:
--   Neighborhood: proj N rel
-- statement:
--   The Neighborhood construction uses the proj N rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L323-L324
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L323-L324

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}
open ApproximableMap

theorem Scott1980.Neighborhood.projN_rel {n : ℕ} {W : Set (ℕ × α)} {X : Set α} :
    (projN V n).rel W X ↔ (iterSys V).mem W ∧ V.mem X ∧ fiber W n ⊆ X := by sorry
