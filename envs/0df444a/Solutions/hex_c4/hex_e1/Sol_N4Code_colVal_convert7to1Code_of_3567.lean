-- Prove2me | solution 1 for N4Code.colVal_convert7to1Code_of_3567
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:51.455138+00:00
-- url     : https://prove2.me/submissions/68779443-4467-4b61-aa63-9db7613606c0

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_34.hex_fc.Thm_N4Code_colVal_mem_17_of_columns07_no0
import Theorems.hex_f3.hex_85.Thm_N4Code_colVal_convert7to1Code_mem
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0)
    (t : Fin n) : colVal (convert7to1Code C t) ∈ ({1,3,5,6} : Finset ℕ) := by
  have hcv : colVal (C t) ∈ ({1,2,3,4,5,6,7} : Finset ℕ) := colVal_mem_17_of_columns07_no0 C h07 h0 t
  simp [Finset.mem_insert, Finset.mem_singleton] at hcv
  rcases hcv with hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7
  · exfalso; have hp : 1 ≤ count C 1 := count_pos_of_colVal C t hc1; omega
  · exfalso; have hp : 1 ≤ count C 2 := count_pos_of_colVal C t hc2; omega
  · exact colVal_convert7to1Code_mem C t (Or.inl hc3)
  · exfalso; have hp : 1 ≤ count C 4 := count_pos_of_colVal C t hc4; omega
  · exact colVal_convert7to1Code_mem C t (Or.inr (Or.inl hc5))
  · exact colVal_convert7to1Code_mem C t (Or.inr (Or.inr (Or.inl hc6)))
  · exact colVal_convert7to1Code_mem C t (Or.inr (Or.inr (Or.inr hc7)))
end N4Code
