-- Prove2me | Theorems.hex_0d.hex_79.Thm_RealIntervals_isBoundedBelow_BoundedInterval
-- name    : RealIntervals.isBoundedBelow_BoundedInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:36:26.448655+00:00
-- url     : https://prove2.me/theorems/0d796a14-ea85-47e2-86e4-4a6485f0c286
-- title:
--   Real Intervals: is Bounded Below Bounded Interval
-- statement:
--   The Real Intervals construction uses the is Bounded Below Bounded Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L296-L298
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L296-L298

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isBoundedBelow_BoundedInterval (I : BoundedInterval)
    : BddBelow (BoundedInterval_as_set I) := by sorry
