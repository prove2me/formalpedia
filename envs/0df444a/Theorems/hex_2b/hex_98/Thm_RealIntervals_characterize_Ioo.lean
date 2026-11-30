-- Prove2me | Theorems.hex_2b.hex_98.Thm_RealIntervals_characterize_Ioo
-- name    : RealIntervals.characterize_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:27.737806+00:00
-- url     : https://prove2.me/theorems/2b98c907-33d6-405a-9a5e-d0d09e1387e8
-- title:
--   Real Intervals: characterize Ioo
-- statement:
--   The Real Intervals construction uses the characterize Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L126-L134
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L126-L134

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.characterize_Ioo {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∉ X) (supX_X : supX ∉ X)
    : X = Ioo infX supX := by sorry
