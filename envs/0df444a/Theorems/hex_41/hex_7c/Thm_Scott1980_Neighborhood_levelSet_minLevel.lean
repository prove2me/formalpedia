-- Prove2me | Theorems.hex_41.hex_7c.Thm_Scott1980_Neighborhood_levelSet_minLevel
-- name    : Scott1980.Neighborhood.levelSet_minLevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:08.529933+00:00
-- url     : https://prove2.me/theorems/417c6509-6a55-5f51-b001-dcb7b4d71d22
-- title:
--   Neighborhood: level Set min Level
-- statement:
--   **`(minLevel k m, minMask k m)` presents the same set as `(k, m)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L250-L253
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L250-L253

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.levelSet_minLevel (k m : ℕ) : levelSet (minLevel k m) (minMask k m) = levelSet k m := by sorry
