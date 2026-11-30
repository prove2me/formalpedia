-- Prove2me | Theorems.hex_44.hex_a9.Thm_Scott1980_Neighborhood_diag_rel
-- name    : Scott1980.Neighborhood.diag_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:06.509232+00:00
-- url     : https://prove2.me/theorems/44a9ce97-ea30-4e9d-ab8c-76af17e90b1b
-- title:
--   Neighborhood: diag rel
-- statement:
--   The Neighborhood construction uses the diag rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L43-L46
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L43-L46

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.diag_rel {Z : Set α} {P : Set (α ⊕ α)} :
    (diag V).rel Z P ↔
      (prod V V).mem P ∧ (idMap V).rel Z (Sum.inl ⁻¹' P) ∧ (idMap V).rel Z (Sum.inr ⁻¹' P) := by sorry
