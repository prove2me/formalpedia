-- Prove2me | Theorems.hex_0c.hex_00.Thm_Scott1980_Neighborhood_uncurry_eq
-- name    : Scott1980.Neighborhood.uncurry_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:08:41.426402+00:00
-- url     : https://prove2.me/theorems/0c00bb77-29c0-53d1-bb9d-790eb2c6b752
-- title:
--   Neighborhood: uncurry eq
-- statement:
--   `uncurry` is the composition `eval ∘ ⟨h ∘ p₀, p₁⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L736-L754
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L736-L754

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.uncurry_eq (h : ApproximableMap V₀ (funSpace V₁ V₂)) :
    uncurry h = (evalMap V₁ V₂).comp (paired (h.comp (proj₀ V₀ V₁)) (proj₁ V₀ V₁)) := by sorry
