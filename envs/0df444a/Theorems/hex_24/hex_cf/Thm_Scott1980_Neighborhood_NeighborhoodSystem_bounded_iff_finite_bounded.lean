-- Prove2me | Theorems.hex_24.hex_cf.Thm_Scott1980_Neighborhood_NeighborhoodSystem_bounded_iff_finite_bounded
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.bounded_iff_finite_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:27:36.51478+00:00
-- url     : https://prove2.me/theorems/24cfc515-2156-55a6-a174-0143a2875d4f
-- title:
--   Neighborhood System: bounded iff finite bounded
-- statement:
--   **Exercise 1.27 — boundedness is finitary.** `X ⊆ |𝒟|` is bounded iff every *finite* subset
--   of `X` is bounded. The forward direction reuses any global bound. The reverse direction is the
--   content: assemble `C = ⋃_{x∈X} x` (the neighbourhoods of all members of `X`); `C` is finitely
--   consistent because any finite sequence drawn from `C` comes from finitely many members of `X`,
--   which form a finite subset, hence bounded — that bound's filter contains the whole finite
--   sequence, so its intersection lies in `𝒟`. The least filter `leastFilter C` (Exercise 1.18) is
--   then an upper bound of `X`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L118-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L118-L143

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.bounded_iff_finite_bounded (X : Set V.Element) :
    V.Bounded X ↔ ∀ S : Set V.Element, S ⊆ X → S.Finite → V.Bounded S := by sorry
