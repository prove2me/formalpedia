-- Prove2me | Theorems.hex_0b.hex_c3.Thm_RealIntervals_characterize_singleton
-- name    : RealIntervals.characterize_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:53.121958+00:00
-- url     : https://prove2.me/theorems/0bc39edc-4674-58b3-a4ea-843560fbaf0e
-- title:
--   Real Intervals: characterize singleton
-- statement:
--   The Real Intervals construction uses the characterize singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L170-L179
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L170-L179

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.characterize_singleton {X : Set ℝ} {a : ℝ}
    (h_infX : IsGLB X a) (h_supX : IsLUB X a)
    : (X = {a}) := by sorry
