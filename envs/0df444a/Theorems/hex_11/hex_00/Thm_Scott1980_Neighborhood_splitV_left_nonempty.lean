-- Prove2me | Theorems.hex_11.hex_00.Thm_Scott1980_Neighborhood_splitV_left_nonempty
-- name    : Scott1980.Neighborhood.splitV_left_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:34:23.807054+00:00
-- url     : https://prove2.me/theorems/11002f77-b104-5aa0-85f8-1d0117336fa8
-- title:
--   Neighborhood: split V left nonempty
-- statement:
--   The Neighborhood construction uses the split V left nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L393-L395
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L393-L395

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_left_nonempty (n : ℕ) :
    (levelSet (splitVMinLevel n + 1) (2 ^ splitVBit n)).Nonempty := by sorry
