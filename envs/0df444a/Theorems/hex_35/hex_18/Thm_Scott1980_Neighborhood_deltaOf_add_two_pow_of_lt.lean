-- Prove2me | Theorems.hex_35.hex_18.Thm_Scott1980_Neighborhood_deltaOf_add_two_pow_of_lt
-- name    : Scott1980.Neighborhood.deltaOf_add_two_pow_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:16.100606+00:00
-- url     : https://prove2.me/theorems/3518b098-cf4e-5b71-82cf-a7a5508f6857
-- title:
--   Neighborhood: delta Of add two pow of lt
-- statement:
--   Adding `2ⁿ` never disturbs bits strictly below `n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L696-L698
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L696-L698

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.deltaOf_add_two_pow_of_lt {n : ℕ} (m : ℕ) {i : ℕ} (hi : i < n) :
    deltaOf (m + 2 ^ n) i = deltaOf m i := by sorry
