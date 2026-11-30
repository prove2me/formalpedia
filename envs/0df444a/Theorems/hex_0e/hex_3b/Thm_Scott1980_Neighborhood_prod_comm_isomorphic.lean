-- Prove2me | Theorems.hex_0e.hex_3b.Thm_Scott1980_Neighborhood_prod_comm_isomorphic
-- name    : Scott1980.Neighborhood.prod_comm_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:31:39.815132+00:00
-- url     : https://prove2.me/theorems/0e3bf13c-0c11-508f-baca-d3c0962bbeae
-- title:
--   Neighborhood: prod comm isomorphic
-- statement:
--   **Exercise 3.15(i).** `𝒟₀ × 𝒟₁ ≅ 𝒟₁ × 𝒟₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L86-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L86-L86

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.prod_comm_isomorphic : prod V₀ V₁ ≅ᴰ prod V₁ V₀ := by sorry
