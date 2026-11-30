-- Prove2me | Theorems.hex_0a.hex_17.Thm_RealIntervals_closure_BoundedInterval
-- name    : RealIntervals.closure_BoundedInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:21.713839+00:00
-- url     : https://prove2.me/theorems/0a1717cc-bdd7-5ab0-b3b9-5a725ccf2576
-- title:
--   Real Intervals: closure Bounded Interval
-- statement:
--   The Real Intervals construction uses the closure Bounded Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L283-L294
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L283-L294

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.closure_BoundedInterval (I : BoundedInterval) : closure (BoundedInterval_as_set I) = Icc I.left_endpoint I.right_endpoint := by sorry
