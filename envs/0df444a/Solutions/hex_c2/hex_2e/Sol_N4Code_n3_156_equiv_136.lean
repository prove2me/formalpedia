-- Prove2me | solution 1 for N4Code.n3_156_equiv_136
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:13.05727+00:00
-- url     : https://prove2.me/submissions/4fda2c1b-1c92-4ac1-92b4-fcbedd731875

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_5e.hex_9b.Thm_N4Code_equiv_types3
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (h1 : count C 1 = 1) (h5 : count C 5 = 1) (h6 : count C 6 = 1) (h3 : count C 3 = 0)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    Equivalent C code136 := by
  have h1pos : 1 ≤ count C 1 := by rw [h1]
  have h5pos : 1 ≤ count C 5 := by rw [h5]
  have h6pos : 1 ≤ count C 6 := by rw [h6]
  rcases exists_col_of_colVal C 1 h1pos with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C 5 h5pos with ⟨t5, ht5⟩
  rcases exists_col_of_colVal C 6 h6pos with ⟨t6, ht6⟩
  have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1 := colVal_unique_of_count_one (C := C) t1 ht1 h1
  have huniq5 : ∀ u : Fin 3, colVal (C u) = 5 → u = t5 := colVal_unique_of_count_one (C := C) t5 ht5 h5
  have huniq6 : ∀ u : Fin 3, colVal (C u) = 6 → u = t6 := colVal_unique_of_count_one (C := C) t6 ht6 h6
  have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
    intro t
    rcases hcols t with hv1 | hv3 | hv5 | hv6
    · left; exact hv1
    · exfalso; have hp : 1 ≤ count C 3 := count_pos_of_colVal C t hv3; omega
    · right; left; exact hv5
    · right; right; exact hv6
  have htne15 : t1 ≠ t5 := by
    intro heq
    have hv : colVal (C t1) = 5 := by rw [heq]; exact ht5
    norm_num [ht1] at hv
  have htne16 : t1 ≠ t6 := by
    intro heq
    have hv : colVal (C t1) = 6 := by rw [heq]; exact ht6
    norm_num [ht1] at hv
  have htne56 : t5 ≠ t6 := by
    intro heq
    have hv : colVal (C t5) = 6 := by rw [heq]; exact ht6
    norm_num [ht5] at hv
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hc5 : C t5 = col5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
  have hc6 : C t6 = col6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
  have hD0 : code136 0 = rowPermute rho15 (C t1) := by
    simp [code136, hc1]
    decide
  have hD1 : code136 1 = rowPermute rho15 (C t5) := by
    simp [code136, hc5]
    decide
  have hD2 : code136 2 = rowPermute rho15 (C t6) := by
    simp [code136, hc6]
    decide
  exact equiv_types3 C code136 1 5 6 rho15 (fun _ => false) t1 t5 t6 ht1 ht5 ht6 huniq1 huniq5 huniq6 htypes htne15 htne16 htne56 hD0 hD1 hD2
end N4Code
