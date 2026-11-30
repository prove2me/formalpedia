-- Prove2me | Theorems.hex_32.hex_14.Thm_Scott1980_Neighborhood_NeighborhoodSystem_subset_leastFilter
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.subset_leastFilter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:10:32.133458+00:00
-- url     : https://prove2.me/theorems/3214998c-e833-55d4-991c-b8b4d6fcd556
-- title:
--   Neighborhood System: subset least Filter
-- statement:
--   `C ⊆ leastFilter C`: every member of `C` is in the least filter.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L147-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L147-L152

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.subset_leastFilter (C : Set (Set α)) (hCsub : ∀ X ∈ C, V.mem X)
    (hC : V.FinitelyConsistent C) {W : Set α} (hW : W ∈ C) :
    (V.leastFilter C hCsub hC).mem W := by sorry
