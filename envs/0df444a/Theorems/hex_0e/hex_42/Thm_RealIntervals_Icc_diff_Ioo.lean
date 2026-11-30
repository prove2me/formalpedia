-- Prove2me | Theorems.hex_0e.hex_42.Thm_RealIntervals_Icc_diff_Ioo
-- name    : RealIntervals.Icc_diff_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:22.165883+00:00
-- url     : https://prove2.me/theorems/0e42b1ec-3a4f-4530-a35b-1cd01652c510
-- title:
--   Real Intervals: Icc diff Ioo
-- statement:
--   The Real Intervals construction uses the Icc diff Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L317-L328
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L317-L328

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.Icc_diff_Ioo {a b : ℝ} (lt : a < b) : (Icc a b) \ (Ioo a b) = {a, b} := by sorry
