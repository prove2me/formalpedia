-- Prove2me | Theorems.hex_1b.hex_4a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_eq_iUnion_principal
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.eq_iUnion_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:46.598476+00:00
-- url     : https://prove2.me/theorems/1b4a2a48-fca6-50f4-a4bb-3e830f77bbfb
-- title:
--   Neighborhood System: eq i Union principal
-- statement:
--   **Factoid 1.7b (Scott 1981, PRG-19).** "It is also obvious from the definitions that for each
--   `x ∈ |𝒟|`, `x = ⋃ {↑X ∣ X ∈ x}`." In membership form (the union over a `Set (Set α)` made
--   concrete): a neighbourhood `Z` is in `x` iff `Z` lies in the principal filter `↑X` of *some*
--   member `X` of `x`.
--
--   `→` uses `X = Z` (`Z ∈ ↑Z` as `Z ⊆ Z`); `←` is upward closure `up_mem` (`X ⊆ Z`, `Z ∈ 𝒟`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L389-L395
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L389-L395

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.eq_iUnion_principal (x : V.Element) {Z : Set α} :
    x.mem Z ↔ ∃ X, ∃ hX : x.mem X, (V.principal (x.sub hX)).mem Z := by sorry
