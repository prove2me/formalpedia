-- Prove2me | Theorems.hex_2f.hex_de.Thm_Scott1980_Neighborhood_decodeRat_ratMaxCode
-- name    : Scott1980.Neighborhood.decodeRat_ratMaxCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:57:10.701356+00:00
-- url     : https://prove2.me/theorems/2fde80de-9cbd-4f6d-8005-8acca4c0f233
-- title:
--   Neighborhood: decode Rat rat Max Code
-- statement:
--   The Neighborhood construction uses the decode Rat rat Max Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L200-L209
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L200-L209

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_ratMaxCode (c1 c2 : ℕ) :
    decodeRat (ratMaxCode (Nat.pair c1 c2)) = max (decodeRat c1) (decodeRat c2) := by sorry
