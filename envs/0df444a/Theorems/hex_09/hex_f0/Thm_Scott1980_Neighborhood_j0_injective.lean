-- Prove2me | Theorems.hex_09.hex_f0.Thm_Scott1980_Neighborhood_j0_injective
-- name    : Scott1980.Neighborhood.j0_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:26:58.636391+00:00
-- url     : https://prove2.me/theorems/09f0fe96-c1b2-5638-b79f-8d5b7c867651
-- title:
--   Neighborhood: j0 injective
-- statement:
--   The Neighborhood construction uses the j0 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62C.lean#L167-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62C.lean#L167-L169

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_e4.hex_36.Def_Scott1980_Neighborhood_Example62C
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
variable {α β γ : Type*}

theorem Scott1980.Neighborhood.j0_injective {X X' : Set α}
    (h : (j0 X : Set (Option (α ⊕ β ⊕ γ))) = j0 X') : X = X' := by sorry
