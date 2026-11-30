-- Prove2me | solution 1 for N4Code.linY3_true_implies_2w3_le_n3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:15.560564+00:00
-- url     : https://prove2.me/submissions/db57cacc-7e49-4efe-9744-eefd47b46aa7

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_7a.hex_e0.Thm_N4Code_linY3_true_implies
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    2 * w_i (linearCode n3 n5 n6) 3 y ≤ n3 := by
  have h := linY3_true_implies y t hcol ht hy
  rcases h with ⟨he0, he2, he3⟩
  rw [linear_dRow0, linear_dRow1] at he0
  rw [linear_dRow0, linear_dRow2] at he2
  rw [linear_dRow0, linear_dRow3] at he3
  have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 3 y) (le_of_eq linear_count_3)
  omega
end N4Code
