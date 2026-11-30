-- Prove2me | solution 1 for N4Code.dPp_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:58.561412+00:00
-- url     : https://prove2.me/submissions/e72c0906-811c-485f-8499-53df37b0eee5

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_35.hex_bc.Thm_N4Code_swap01_apply2
import Theorems.hex_b7.hex_83.Thm_N4Code_wordFlip01_flipBit
import Theorems.hex_ac.hex_ae.Thm_N4Code_dRow_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    dPp (swapRows01Code C) t (wordFlip01 C y) = dPp C t y := by
  unfold dPp dP
  rw [← wordFlip01_flipBit C t hcol y]
  change dRow (swapRows01Code C) 2 (wordFlip01 C (flipBit t y)) = dRow C 2 (flipBit t y)
  rw [dRow_swapRows01 C h07 2 (flipBit t y), swap01_apply2]
end N4Code
