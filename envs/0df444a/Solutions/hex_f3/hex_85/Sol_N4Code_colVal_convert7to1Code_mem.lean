-- Prove2me | solution 1 for N4Code.colVal_convert7to1Code_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:13.260491+00:00
-- url     : https://prove2.me/submissions/00be8523-162b-408b-9a98-3560a921356a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7) :
    colVal (convert7to1Code C t) ∈ ({1,3,5,6} : Finset ℕ) := by
  rcases hcol with h3 | h5 | h6 | h7
  · have hc : C t = colOfNat 3 := by rw [← colOfNat_colVal (C t), h3]
    unfold convert7to1Code flip357
    rw [hc]; decide
  · have hc : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), h5]
    unfold convert7to1Code flip357
    rw [hc]; decide
  · have hc : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), h6]
    unfold convert7to1Code flip357
    rw [hc]; decide
  · have hc : C t = colOfNat 7 := by rw [← colOfNat_colVal (C t), h7]
    unfold convert7to1Code flip357
    rw [hc]; decide
end N4Code
