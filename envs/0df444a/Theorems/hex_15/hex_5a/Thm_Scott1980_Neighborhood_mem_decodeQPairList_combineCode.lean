-- Prove2me | Theorems.hex_15.hex_5a.Thm_Scott1980_Neighborhood_mem_decodeQPairList_combineCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_combineCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:10.813717+00:00
-- url     : https://prove2.me/theorems/155adf92-db9b-5f4e-b40d-ecc4411108e7
-- title:
--   Neighborhood: mem decode QPair List combine Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List combine Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L95-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L95-L111

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_decodeQPairList_combineCode (c1 c2 : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (combineCode c1 c2) ↔
      ∃ p1 ∈ decodeQPairList c1, ∃ p2 ∈ decodeQPairList c2, p = (p1.1 ⊔ p2.1, p1.2 ⊓ p2.2) := by sorry
