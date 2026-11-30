-- Prove2me | Theorems.hex_3d.hex_be.Thm_RealIntervals_characterize_Iic
-- name    : RealIntervals.characterize_Iic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:43.637799+00:00
-- url     : https://prove2.me/theorems/3dbeae7f-a89d-46f1-aae5-ce733603157f
-- title:
--   Real Intervals: characterize Iic
-- statement:
--   The Real Intervals construction uses the characterize Iic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L417-L427
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L417-L427

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.characterize_Iic {X : Set ℝ} (conn : IsConnected X)
    {supX : ℝ} (h_supX : IsLUB X supX) (supX_X : supX ∈ X)
    (below : ¬ BddBelow X) : X = Iic supX := by sorry
