-- Prove2me | solution 1 for N4Code.dCode_lt_of_new_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:10.918615+00:00
-- url     : https://prove2.me/submissions/a85cbaf3-d6b4-4814-ba87-b11f6e5575b1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_db.hex_9f.Thm_N4Code_dCode_le_row
import Theorems.hex_f8.hex_4a.Thm_N4Code_le_min4
import Theorems.hex_50.hex_01.Thm_N4Code_hammingDist_pos_of_ne
import Theorems.hex_1b.hex_e9.Thm_N4Code_hammingDist_self


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (j' : Fin 4)
    (hnew : ∀ j : Fin 4, row C j ≠ row C' j') :
    dCode C' (row C' j') < dCode C (row C' j') := by
  have h0 : dCode C' (row C' j') = 0 := by
    have hle := dCode_le_row C' j' (row C' j')
    rw [hammingDist_self] at hle
    omega
  have h1 : 1 ≤ dCode C (row C' j') := by
    unfold dCode
    apply le_min4
    · exact hammingDist_pos_of_ne (hnew 0)
    · exact hammingDist_pos_of_ne (hnew 1)
    · exact hammingDist_pos_of_ne (hnew 2)
    · exact hammingDist_pos_of_ne (hnew 3)
  omega
end N4Code
