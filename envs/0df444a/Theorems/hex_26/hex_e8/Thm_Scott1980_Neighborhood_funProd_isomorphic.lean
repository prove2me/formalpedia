-- Prove2me | Theorems.hex_26.hex_e8.Thm_Scott1980_Neighborhood_funProd_isomorphic
-- name    : Scott1980.Neighborhood.funProd_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:02.916565+00:00
-- url     : https://prove2.me/theorems/26e80fad-9c24-56cd-b3e4-b509fcdd7747
-- title:
--   Neighborhood: fun Prod isomorphic
-- statement:
--   **Exercise 3.24(i).** `(𝒟₀ → (𝒟₁ × 𝒟₂)) ≅ (𝒟₀ → 𝒟₁) × (𝒟₀ → 𝒟₂)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324.lean#L72-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324.lean#L72-L74

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_ca.hex_8b.Def_Scott1980_Neighborhood_Exercise324
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.funProd_isomorphic :
    funSpace V₀ (prod V₁ V₂) ≅ᴰ prod (funSpace V₀ V₁) (funSpace V₀ V₂) := by sorry
