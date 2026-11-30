-- Prove2me | Theorems.hex_38.hex_72.Thm_Scott1980_Neighborhood_Exercise514_id_le_Graph_Fun
-- name    : Scott1980.Neighborhood.Exercise514.id_le_Graph_Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:42.795272+00:00
-- url     : https://prove2.me/theorems/38722aa2-b294-5451-98ef-2bde08bc7474
-- title:
--   Exercise514: id le Graph Fun
-- statement:
--   **`graph ∘ fun ⊇ λx.x`**: `u ⊆ Graph (Fun u)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L171-L175
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L171-L175

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.id_le_Graph_Fun (u : Set ℕ) : u ⊆ Graph (Fun u) := by sorry
