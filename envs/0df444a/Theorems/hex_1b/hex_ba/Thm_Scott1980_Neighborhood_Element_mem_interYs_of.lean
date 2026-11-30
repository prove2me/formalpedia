-- Prove2me | Theorems.hex_1b.hex_ba.Thm_Scott1980_Neighborhood_Element_mem_interYs_of
-- name    : Scott1980.Neighborhood.Element.mem_interYs_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:46.376462+00:00
-- url     : https://prove2.me/theorems/1bbaf199-6ad6-42ea-92d1-a373dac801d8
-- title:
--   Element: mem inter Ys of
-- statement:
--   A filter `z` contains the finite intersection `⋂{Yᵢ ∣ X ⊆ Xᵢ}` (inside `Δ₁`) as soon as it
--   contains each `Yᵢ` whose input `Xᵢ ⊇ X`. (The element-side analogue of `rel_interYs`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L40-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L40-L59

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_24.hex_e0.Def_Scott1980_Neighborhood_Exercise328
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Element.mem_interYs_of (z : V₁.Element) {L : List (Set α × Set β)} {X : Set α}
    (hall : ∀ p ∈ L, X ⊆ p.1 → z.mem p.2) : z.mem (interYs V₁.master L X) := by sorry
