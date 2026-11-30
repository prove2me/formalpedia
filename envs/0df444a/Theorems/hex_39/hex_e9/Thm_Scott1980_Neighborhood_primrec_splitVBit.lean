-- Prove2me | Theorems.hex_39.hex_e9.Thm_Scott1980_Neighborhood_primrec_splitVBit
-- name    : Scott1980.Neighborhood.primrec_splitVBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:18.794111+00:00
-- url     : https://prove2.me/theorems/39e907e0-3f83-556b-bf7b-cdaaa936e5fa
-- title:
--   Neighborhood: primrec split VBit
-- statement:
--   The Neighborhood construction uses the primrec split VBit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L283-L289
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L283-L289

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVBit : Nat.Primrec splitVBit := by sorry
