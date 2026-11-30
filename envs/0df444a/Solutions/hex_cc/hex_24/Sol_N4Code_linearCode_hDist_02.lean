-- Prove2me | solution 1 for N4Code.linearCode_hDist_02
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:57.036737+00:00
-- url     : https://prove2.me/submissions/b710aada-257f-46fe-87fa-59cbfadc4c28

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_5d.hex_38.Thm_N4Code_hammingDist_rows_of_types
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨0, by decide⟩) (row (linearCode a b c) ⟨2, by decide⟩) = a + c := by
  have hS : ∀ t : Fin (a + b + c), colVal (linearCode a b c t) ∈ ({3, 5, 6} : Finset ℕ) := by
    intro t
    rcases linear_col_type (n3 := a) (n5 := b) (n6 := c) t with h3 | h5 | h6
    · simp [h3]
    · simp [h5]
    · simp [h6]
  rw [hammingDist_rows_of_types (linearCode a b c) ⟨0, by decide⟩ ⟨2, by decide⟩ ({3, 5, 6} : Finset ℕ) hS]
  have h3a : (3 : ℕ).testBit 3 = false := by decide
  have h3b : (3 : ℕ).testBit 1 = true := by decide
  have h5a : (5 : ℕ).testBit 3 = false := by decide
  have h5b : (5 : ℕ).testBit 1 = false := by decide
  have h6a : (6 : ℕ).testBit 3 = false := by decide
  have h6b : (6 : ℕ).testBit 1 = true := by decide
  simp [Finset.sum_insert, h3a, h3b, h5a, h5b, h6a, h6b,
    linear_count_3, linear_count_6]
end N4Code
