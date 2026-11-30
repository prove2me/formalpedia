-- Prove2me | Theorems.hex_20.hex_33.Thm_Scott1980_Neighborhood_presentedIntervals_nonempty_iff
-- name    : Scott1980.Neighborhood.presentedIntervals_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:31.198136+00:00
-- url     : https://prove2.me/theorems/20336d34-4840-521c-8929-7e67b8848e34
-- title:
--   Neighborhood: presented Intervals nonempty iff
-- statement:
--   **A presented union of intervals is non-empty iff some pair in the list is itself non-degenerate**
--   (`p.1 < p.2`): every degenerate pair contributes the empty interval, and a single non-degenerate pair
--   already witnesses non-emptiness (via its left endpoint).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L387-L394
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L387-L394

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_nonempty_iff (L : List (ℚ × ℚ)) :
    (presentedIntervals L).Nonempty ↔ ∃ p ∈ L, p.1 < p.2 := by sorry
