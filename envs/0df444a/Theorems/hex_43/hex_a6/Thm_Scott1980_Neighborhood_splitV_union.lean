-- Prove2me | Theorems.hex_43.hex_a6.Thm_Scott1980_Neighborhood_splitV_union
-- name    : Scott1980.Neighborhood.splitV_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:37:21.747137+00:00
-- url     : https://prove2.me/theorems/43a6a781-cbdf-4335-a076-cfb659eb61cb
-- title:
--   Neighborhood: split V union
-- statement:
--   **Exercise 8.12(e)(b), covering**: `splitVLeft`/`splitVRight` reunite to `VX n` — transcribes
--   `V_no_minimal`'s `hUnion` verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L453-L466
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L453-L466

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_union (n : ℕ) : VX (splitVLeft n) ∪ VX (splitVRight n) = VX n := by sorry
