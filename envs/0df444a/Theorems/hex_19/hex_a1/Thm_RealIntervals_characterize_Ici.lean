-- Prove2me | Theorems.hex_19.hex_a1.Thm_RealIntervals_characterize_Ici
-- name    : RealIntervals.characterize_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:37.29441+00:00
-- url     : https://prove2.me/theorems/19a1a08c-b749-59e7-a43f-457b7a46772e
-- title:
--   Real Intervals: characterize Ici
-- statement:
--   The Real Intervals construction uses the characterize Ici property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L382-L392
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L382-L392

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.characterize_Ici {X : Set ℝ} (conn : IsConnected X)
    {infX : ℝ} (h_infX : IsGLB X infX) (infX_X : infX ∈ X)
    (above : ¬ BddAbove X) : X = Ici infX := by sorry
