-- Prove2me | solution 1 for N4Code.lin_dRow2_flip_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:08.105493+00:00
-- url     : https://prove2.me/submissions/8b4753fd-cc64-4f22-9fe1-4e9a9a6b5a94

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_5e.hex_06.Thm_N4Code_w3_flip_false
import Theorems.hex_13.hex_8d.Thm_N4Code_w5_flip
import Theorems.hex_6b.hex_aa.Thm_N4Code_w6_flip
import Theorems.hex_a9.hex_0f.Thm_N4Code_linear_w3_lt_n3_of_false
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false) :
    dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flipBit t y) + 1 =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
  rw [linear_dRow2 (flipBit t y), linear_dRow2 y]
  have hw3 := w3_flip_false (C := linearCode n3 n5 n6) t y hcol ht
  have hw5 := w5_flip (C := linearCode n3 n5 n6) t y hcol
  have hw6 := w6_flip (C := linearCode n3 n5 n6) t y hcol
  have hw3lt : w_i (linearCode n3 n5 n6) 3 y < n3 :=
    linear_w3_lt_n3_of_false y t hcol ht
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 5 y) (le_of_eq linear_count_5)
  have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 6 y) (le_of_eq linear_count_6)
  rw [hw5, hw6]
  omega
end N4Code
