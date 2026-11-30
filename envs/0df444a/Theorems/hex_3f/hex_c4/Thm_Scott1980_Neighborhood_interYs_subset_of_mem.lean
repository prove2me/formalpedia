-- Prove2me | Theorems.hex_3f.hex_c4.Thm_Scott1980_Neighborhood_interYs_subset_of_mem
-- name    : Scott1980.Neighborhood.interYs_subset_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:34:25.693602+00:00
-- url     : https://prove2.me/theorems/3fc4f174-685e-5e22-924a-8f5e08633867
-- title:
--   Neighborhood: inter Ys subset of mem
-- statement:
--   `interYs` contains `Yⱼ` whenever `Xⱼ ⊆ X`-indexed: in particular `interYs m L Xⱼ ⊆ Yⱼ` for
--   `(Xⱼ, Yⱼ) ∈ L`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L346-L348
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L346-L348

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.interYs_subset_of_mem {m : Set β} {L : List (Set α × Set β)} {p : Set α × Set β}
    (hp : p ∈ L) : interYs m L p.1 ⊆ p.2 := by sorry
