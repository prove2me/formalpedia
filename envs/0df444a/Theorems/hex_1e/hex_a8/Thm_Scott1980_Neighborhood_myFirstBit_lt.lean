-- Prove2me | Theorems.hex_1e.hex_a8.Thm_Scott1980_Neighborhood_myFirstBit_lt
-- name    : Scott1980.Neighborhood.myFirstBit_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:31:38.116443+00:00
-- url     : https://prove2.me/theorems/1ea87800-a7e2-5adb-b1a2-3f562760273b
-- title:
--   Neighborhood: my First Bit lt
-- statement:
--   **`myFirstBit` finds a genuine witness whenever one exists below `N`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L121-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L121-L125

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.myFirstBit_lt {m N : ℕ} (h : ∃ ℓ < N, m.testBit ℓ = true) : myFirstBit m N < N := by sorry
