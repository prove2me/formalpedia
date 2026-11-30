-- Prove2me | Theorems.hex_2e.hex_a5.Thm_RealIntervals_isConnected_BoundedInterval
-- name    : RealIntervals.isConnected_BoundedInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:36:15.884934+00:00
-- url     : https://prove2.me/theorems/2ea54f14-a4a8-4744-9289-032d2c12a9d6
-- title:
--   Real Intervals: is Connected Bounded Interval
-- statement:
--   The Real Intervals construction uses the is Connected Bounded Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L255-L263
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L255-L263

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isConnected_BoundedInterval (I : BoundedInterval)
    : IsConnected (BoundedInterval_as_set I) := by sorry
