-- Prove2me | Theorems.hex_00.hex_8e.Thm_Scott1980_Neighborhood_principal_isCompactElt
-- name    : Scott1980.Neighborhood.principal_isCompactElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:15.589482+00:00
-- url     : https://prove2.me/theorems/008ecbae-d781-5e64-aa97-75a5695cd6d9
-- title:
--   Neighborhood: principal is Compact Elt
-- statement:
--   The Neighborhood construction uses the principal is Compact Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L149-L150
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L149-L150

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.principal_isCompactElt {X : Set γ} (hX : V.mem X) : IsCompactElt (V.principal hX) := by sorry
