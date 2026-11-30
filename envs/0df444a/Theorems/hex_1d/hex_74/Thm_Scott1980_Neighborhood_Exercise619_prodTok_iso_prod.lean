-- Prove2me | Theorems.hex_1d.hex_74.Thm_Scott1980_Neighborhood_Exercise619_prodTok_iso_prod
-- name    : Scott1980.Neighborhood.Exercise619.prodTok_iso_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:54.19346+00:00
-- url     : https://prove2.me/theorems/1d745f98-5c6d-5e18-b15c-e8b37d79686c
-- title:
--   Exercise619: prod Tok iso prod
-- statement:
--   **Exercise 6.19 — *"Are these correct up to isomorphism?"* (product).** Scott's uniform
--   `{0,1}*`-presentation `𝒟₀ × 𝒟₁` is isomorphic, as a domain, to the abstract product of Definition 3.1.
--   Both compute the same domain `|D₀| × |D₁|` (via `prodTokEquiv` and Scott's `prodEquiv`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L618-L619
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L618-L619

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.prodTok_iso_prod : prodTok D₀ D₁ ≅ᴰ prod D₀ D₁ := by sorry
