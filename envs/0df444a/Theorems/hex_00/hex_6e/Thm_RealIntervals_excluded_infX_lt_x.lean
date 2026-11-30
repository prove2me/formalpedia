-- Prove2me | Theorems.hex_00.hex_6e.Thm_RealIntervals_excluded_infX_lt_x
-- name    : RealIntervals.excluded_infX_lt_x
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:12.251975+00:00
-- url     : https://prove2.me/theorems/006e1928-9d8f-47db-a926-4eef33cbe042
-- title:
--   Real Intervals: excluded inf X lt x
-- statement:
--   The Real Intervals construction uses the excluded inf X lt x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L95-L101
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L95-L101

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.excluded_infX_lt_x {x infX : ℝ} (xX: x ∈ X)
  (h_infX: IsGLB X infX) (infX_X : infX ∉ X) : infX < x := by sorry
