-- Prove2me | Theorems.hex_17.hex_61.Thm_Scott1980_Neighborhood_recDecidable_presentedIntervals_nonempty
-- name    : Scott1980.Neighborhood.recDecidable_presentedIntervals_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:16.867766+00:00
-- url     : https://prove2.me/theorems/17610c41-217b-5c70-b694-997346fb7e1b
-- title:
--   Neighborhood: rec Decidable presented Intervals nonempty
-- statement:
--   **Non-emptiness of the set presented by a QPair-list code is recursively decidable.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L440-L444
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L440-L444

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.recDecidable_presentedIntervals_nonempty :
    RecDecidable (fun c => (presentedIntervals (decodeQPairList c)).Nonempty) := by sorry
