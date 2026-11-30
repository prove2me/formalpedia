-- Prove2me | Theorems.hex_38.hex_39.Thm_Scott1980_Neighborhood_qpNonemptyChar_eq_one_iff
-- name    : Scott1980.Neighborhood.qpNonemptyChar_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:41.141155+00:00
-- url     : https://prove2.me/theorems/383914c6-7d88-54f0-97fd-c7c86483b3d5
-- title:
--   Neighborhood: qp Nonempty Char eq one iff
-- statement:
--   The Neighborhood construction uses the qp Nonempty Char eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L421-L426
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L421-L426

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.qpNonemptyChar_eq_one_iff (c : ℕ) :
    qpNonemptyChar c = 1 ↔ ∃ e ∈ decodeList c, (decodeRatPair e).1 < (decodeRatPair e).2 := by sorry
