-- Prove2me | solution 1 for N4Code.linY3_implies_same_parity_5_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:45.222243+00:00
-- url     : https://prove2.me/submissions/b92fc8dd-61f4-4998-aad6-280af8af499b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_7a.hex_e0.Thm_N4Code_linY3_true_implies
import Theorems.hex_17.hex_28.Thm_N4Code_linY3_false_implies
import Theorems.hex_9d.hex_fd.Thm_N4Code_linear_e0e1_implies_even_sum
import Theorems.hex_4f.hex_5b.Thm_N4Code_linear_e2e3_implies_even_sum

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    (Even n5 ↔ Even n6) := by
  by_cases ht : y t = true
  · have h := linY3_true_implies y t hcol ht hy
    exact Nat.even_add.mp (linear_e0e1_implies_even_sum y h.1)
  · have ht' : y t = false := by simp [ht]
    have h := linY3_false_implies y t hcol ht' hy
    exact Nat.even_add.mp (linear_e2e3_implies_even_sum y h.1)
end N4Code
