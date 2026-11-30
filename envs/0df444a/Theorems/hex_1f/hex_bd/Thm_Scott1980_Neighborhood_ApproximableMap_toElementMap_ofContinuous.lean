-- Prove2me | Theorems.hex_1f.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofContinuous
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_ofContinuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:25:57.528819+00:00
-- url     : https://prove2.me/theorems/1fbdfecf-43a4-571a-80cc-f52e743a269e
-- title:
--   Approximable Map: to Element Map of Continuous
-- statement:
--   **Exercise 2.13 — the round trip.** `ofContinuous c hc` induces exactly `c`:
--   `(ofContinuous c hc)(x) = c(x)` for all `x`. Exercise 2.9 reduces `f(x)` to a union over finite
--   approximants `↑X` (`X ∈ x`), where `ofMono` evaluates to `c(↑X)`; the union formula
--   `mem_iff_principal_of_continuous` then re-assembles `c(x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L171-L182
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L171-L182

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_ofContinuous (c : V₀.Element → V₁.Element) (hc : Continuous c)
    (x : V₀.Element) : (ofContinuous c hc).toElementMap x = c x := by sorry
