-- Prove2me | Theorems.hex_3b.hex_1b.Thm_Scott1980_Neighborhood_eq_principal_of_isCompactElt
-- name    : Scott1980.Neighborhood.eq_principal_of_isCompactElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:56:55.140361+00:00
-- url     : https://prove2.me/theorems/3b1bbea3-e83c-5eaf-9495-f334c3b758bf
-- title:
--   Neighborhood: eq principal of is Compact Elt
-- statement:
--   **Compact elements are principal** — the converse of `principal_isCompactElt`, via
--   algebraicity: test compactness against `x`'s own principal-approximant family.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L154-L160
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L154-L160

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.eq_principal_of_isCompactElt {x : V.Element} (hx : IsCompactElt x) :
    ∃ (X : Set γ) (hX : V.mem X), x = V.principal hX := by sorry
