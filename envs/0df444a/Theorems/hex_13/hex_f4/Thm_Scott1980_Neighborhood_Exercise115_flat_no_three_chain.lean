-- Prove2me | Theorems.hex_13.hex_f4.Thm_Scott1980_Neighborhood_Exercise115_flat_no_three_chain
-- name    : Scott1980.Neighborhood.Exercise115.flat_no_three_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.502271+00:00
-- url     : https://prove2.me/theorems/13f4bad5-dd80-5d9b-b5ec-4cc635757b91
-- title:
--   Exercise115: flat no three chain
-- statement:
--   **Flat has no strict 3-chain** (`a ⊏ b ⊏ c` is impossible): `⊥` is least and atoms are maximal.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L131-L135
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L131-L135

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.flat_no_three_chain : ¬ ∃ a b c : flat.Element, a < b ∧ b < c := by sorry
