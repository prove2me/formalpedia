-- Prove2me | solution 1 for N4Code.lin_dRow3_flip_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:35.712317+00:00
-- url     : https://prove2.me/submissions/5a4d3ff8-7306-4cd8-810d-c41041b4deb9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_c2.hex_30.Thm_N4Code_w3_flip_true
import Theorems.hex_13.hex_8d.Thm_N4Code_w5_flip
import Theorems.hex_6b.hex_aa.Thm_N4Code_w6_flip
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true) :
    dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y + 1 := by
  rw [linear_dRow3 (flipBit t y), linear_dRow3 y]
  have hw3 := w3_flip_true (C := linearCode n3 n5 n6) t y hcol ht
  have hw5 := w5_flip (C := linearCode n3 n5 n6) t y hcol
  have hw6 := w6_flip (C := linearCode n3 n5 n6) t y hcol
  have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 3 y) (le_of_eq linear_count_3)
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 5 y) (le_of_eq linear_count_5)
  have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 6 y) (le_of_eq linear_count_6)
  rw [hw5, hw6]
  omega
end N4Code
