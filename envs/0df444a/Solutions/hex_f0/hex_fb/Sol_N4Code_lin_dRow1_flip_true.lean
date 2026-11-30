-- Prove2me | solution 1 for N4Code.lin_dRow1_flip_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:26.068904+00:00
-- url     : https://prove2.me/submissions/a22b199c-8aac-4d05-8e34-7c8770d85278

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_c2.hex_30.Thm_N4Code_w3_flip_true
import Theorems.hex_13.hex_8d.Thm_N4Code_w5_flip
import Theorems.hex_6b.hex_aa.Thm_N4Code_w6_flip

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true) :
    dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flipBit t y) + 1 =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
  rw [linear_dRow1 (flipBit t y), linear_dRow1 y]
  have hw3 := w3_flip_true (C := linearCode n3 n5 n6) t y hcol ht
  have hw5 := w5_flip (C := linearCode n3 n5 n6) t y hcol
  have hw6 := w6_flip (C := linearCode n3 n5 n6) t y hcol
  rw [hw5, hw6]
  omega
end N4Code
