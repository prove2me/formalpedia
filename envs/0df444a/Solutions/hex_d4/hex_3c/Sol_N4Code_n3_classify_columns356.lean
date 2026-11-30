-- Prove2me | solution 1 for N4Code.n3_classify_columns356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:50.351954+00:00
-- url     : https://prove2.me/submissions/485f7c7d-7214-4121-ab6b-2679a116ebcb

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_82.hex_45.Thm_N4Code_degenerate_to_linear_strict
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_d1.hex_1d.Thm_N4Code_linear3_classified


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    InSet3 C ∨ StrictBetter3 C := by
  by_cases hlin : IsLinear C
  · rcases linear3_classified C hlin with hCA | h111 | h120
    · exact Or.inl ⟨CA, equivalent_symm hCA, by simp [InOptimal3]⟩
    · exact Or.inl ⟨linearCode 1 1 1, equivalent_symm h111, by simp [InOptimal3]⟩
    · exact Or.inl ⟨linearCode 1 2 0, equivalent_symm h120, by simp [InOptimal3]⟩
  · have hc1 : count C 1 = 0 := by
      unfold count
      apply Finset.sum_eq_zero
      intro t _
      rcases hcols t with h3 | h5 | h6
      · simp [h3]
      · simp [h5]
      · simp [h6]
    have htot356 : totalCounts C ({3, 5, 6} : Finset ℕ) = 3 := by
      unfold totalCounts count
      rw [Finset.sum_comm]
      calc
        (∑ t : Fin 3, ∑ i ∈ ({3, 5, 6} : Finset ℕ), if colVal (C t) = i then 1 else 0)
            = ∑ t : Fin 3, (1 : ℕ) := by
              apply Finset.sum_congr rfl
              intro t _
              rcases hcols t with h3 | h5 | h6
              · simp [h3]
              · simp [h5]
              · simp [h6]
        _ = 3 := by simp
    have h356 : count C 3 + count C 5 + count C 6 = 3 := by
      unfold totalCounts at htot356
      simp [Finset.sum_insert] at htot356
      omega
    have htot : totalCounts C ({1, 3, 5, 6} : Finset ℕ) = 3 := by
      unfold totalCounts
      simp [Finset.sum_insert, hc1]
      omega
    rcases degenerate_to_linear_strict C (by norm_num : 2 ≤ 3) htot hc1 hlin with ⟨C', hlin', hstrict⟩
    exact Or.inr ⟨C', hstrict⟩
end N4Code
