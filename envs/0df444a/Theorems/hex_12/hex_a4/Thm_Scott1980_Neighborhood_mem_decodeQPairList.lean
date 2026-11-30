-- Prove2me | Theorems.hex_12.hex_a4.Thm_Scott1980_Neighborhood_mem_decodeQPairList
-- name    : Scott1980.Neighborhood.mem_decodeQPairList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:32.029876+00:00
-- url     : https://prove2.me/theorems/12a431a7-a78e-5193-bfa0-19c7800656a1
-- title:
--   Neighborhood: mem decode QPair List
-- statement:
--   The Neighborhood construction uses the mem decode QPair List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L59-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L59-L61

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_decodeQPairList (c : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList c ↔ ∃ e ∈ decodeList c, p = decodeRatPair e := by sorry
