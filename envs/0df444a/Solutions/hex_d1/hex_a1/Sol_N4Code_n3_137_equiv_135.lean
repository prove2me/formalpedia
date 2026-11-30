-- Prove2me | solution 1 for N4Code.n3_137_equiv_135
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:15.962688+00:00
-- url     : https://prove2.me/submissions/157ecbd2-adca-48ed-809c-7cba943b21cf

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_01.hex_5d.Thm_N4Code_n3_columns17_total
import Theorems.hex_5e.hex_9b.Thm_N4Code_equiv_types3
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (h1 : count C 1 = 1) (h3 : count C 3 = 1) (h7 : count C 7 = 1)
    (_h5 : count C 5 = 0) (_h2 : count C 2 = 0) (_h4 : count C 4 = 0) (_h6 : count C 6 = 0)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    Equivalent C code135 := by
  have h1pos : 1 ≤ count C 1 := by rw [h1]
  have h3pos : 1 ≤ count C 3 := by rw [h3]
  have h7pos : 1 ≤ count C 7 := by rw [h7]
  rcases exists_col_of_colVal C 1 h1pos with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C 3 h3pos with ⟨t3, ht3⟩
  rcases exists_col_of_colVal C 7 h7pos with ⟨t7, ht7⟩
  have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1 := colVal_unique_of_count_one (C := C) t1 ht1 h1
  have huniq3 : ∀ u : Fin 3, colVal (C u) = 3 → u = t3 := colVal_unique_of_count_one (C := C) t3 ht3 h3
  have huniq7 : ∀ u : Fin 3, colVal (C u) = 7 → u = t7 := colVal_unique_of_count_one (C := C) t7 ht7 h7
  have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 7 := by
    intro t
    have hm := colVal_mem_of_totalCounts C ({1, 3, 7} : Finset ℕ) (by
      have h17 := n3_columns17_total C hcols
      unfold totalCounts
      simp [Finset.sum_insert]
      unfold totalCounts at h17
      simp [Finset.sum_insert] at h17
      omega) t
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have htne13 : t1 ≠ t3 := by
    intro heq
    have hv : colVal (C t1) = 3 := by rw [heq]; exact ht3
    norm_num [ht1] at hv
  have htne17 : t1 ≠ t7 := by
    intro heq
    have hv : colVal (C t1) = 7 := by rw [heq]; exact ht7
    norm_num [ht1] at hv
  have htne37 : t3 ≠ t7 := by
    intro heq
    have hv : colVal (C t3) = 7 := by rw [heq]; exact ht7
    norm_num [ht3] at hv
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hc3 : C t3 = col3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
  have hc7 : C t7 = colOfNat 7 := by rw [← colOfNat_colVal (C t7), ht7]
  have hD0 : code135 0 = rowPermute rho15 (C t1) := by
    simp [code135, hc1]
    decide
  have hD1 : code135 1 = rowPermute rho15 (C t3) := by
    simp [code135, hc3]
    decide
  have hD2 : code135 2 = rowPermute rho15 (C t7) := by
    simp [code135, hc7]
    decide
  exact equiv_types3 C code135 1 3 7 rho15 (fun _ => false) t1 t3 t7 ht1 ht3 ht7 huniq1 huniq3 huniq7 htypes htne13 htne17 htne37 hD0 hD1 hD2
end N4Code
