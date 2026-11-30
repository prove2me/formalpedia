-- Prove2me | Theorems.hex_39.hex_70.Thm_Scott1980_Neighborhood_ratLtCode_eq_one_iff
-- name    : Scott1980.Neighborhood.ratLtCode_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:13:14.720265+00:00
-- url     : https://prove2.me/theorems/397069e6-13af-5b8b-be09-5fbe7fdc3aaa
-- title:
--   Neighborhood: rat Lt Code eq one iff
-- statement:
--   The Neighborhood construction uses the rat Lt Code eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L169-L176
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L169-L176

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.ratLtCode_eq_one_iff (c1 c2 : ℕ) :
    ratLtCode (Nat.pair c1 c2) = 1 ↔ decodeRat c1 < decodeRat c2 := by sorry
