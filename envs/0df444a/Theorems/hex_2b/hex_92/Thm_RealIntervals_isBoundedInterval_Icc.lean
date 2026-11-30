-- Prove2me | Theorems.hex_2b.hex_92.Thm_RealIntervals_isBoundedInterval_Icc
-- name    : RealIntervals.isBoundedInterval_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:38.263644+00:00
-- url     : https://prove2.me/theorems/2b92f6b5-d7f7-4365-9757-1b4e80b70188
-- title:
--   Real Intervals: is Bounded Interval Icc
-- statement:
--   The Real Intervals construction uses the is Bounded Interval Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L207-L208
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L207-L208

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isBoundedInterval_Icc (a b : ℝ) (lt : a < b) : isBoundedInterval (Icc a b) := by sorry
