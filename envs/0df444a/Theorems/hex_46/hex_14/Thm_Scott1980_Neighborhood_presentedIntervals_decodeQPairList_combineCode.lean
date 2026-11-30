-- Prove2me | Theorems.hex_46.hex_14.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_combineCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_combineCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:14:21.596905+00:00
-- url     : https://prove2.me/theorems/46145de3-7eae-5a9a-86c2-37843c4771a1
-- title:
--   Neighborhood: presented Intervals decode QPair List combine Code
-- statement:
--   **`combineCode` realizes `combineIntervals` at the set level.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L129-L135
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L129-L135

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_combineCode (c1 c2 : ℕ) :
    presentedIntervals (decodeQPairList (combineCode c1 c2))
      = presentedIntervals (decodeQPairList c1) ∩ presentedIntervals (decodeQPairList c2) := by sorry
