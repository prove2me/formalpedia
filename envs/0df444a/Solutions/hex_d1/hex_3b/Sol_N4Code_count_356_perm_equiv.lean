-- Prove2me | solution 1 for N4Code.count_356_perm_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:30.647322+00:00
-- url     : https://prove2.me/submissions/9734e933-c439-4c0e-a58e-fa7a1211e295

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8c.hex_77.Thm_N4Code_exists_type_of_count_pos
import Theorems.hex_00.hex_03.Thm_N4Code_image_type_in_356
import Theorems.hex_ce.hex_eb.Thm_N4Code_count_le_image
import Theorems.hex_4b.hex_c2.Thm_N4Code_sigma_inj_on_pos
import Theorems.hex_d9.hex_f6.Thm_N4Code_linear_sum_counts
import Theorems.hex_75.hex_c6.Thm_N4Code_count0_equiv
import Theorems.hex_93.hex_b7.Thm_N4Code_perm3_cases
import Theorems.hex_51.hex_1f.Thm_N4Code_pair3_cases
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') :
    (count C 3, count C 5, count C 6) = (count C' 3, count C' 5, count C' 6) ∨
      (count C 3, count C 5, count C 6) = (count C' 5, count C' 3, count C' 6) ∨
      (count C 3, count C 5, count C 6) = (count C' 6, count C' 5, count C' 3) ∨
      (count C 3, count C 5, count C 6) = (count C' 5, count C' 6, count C' 3) ∨
      (count C 3, count C 5, count C 6) = (count C' 6, count C' 3, count C' 5) ∨
      (count C 3, count C 5, count C 6) = (count C' 3, count C' 6, count C' 5) := by
  have hcnt0 : count C 0 = count C' 0 := count0_equiv hC hC' h
  rcases h with ⟨ρ, p, f, hh⟩
  have hTot : count C 3 + count C 5 + count C 6 = count C' 3 + count C' 5 + count C' 6 := by
    rw [linear_sum_counts hC, linear_sum_counts hC', hcnt0]
  by_cases h3 : 0 < count C 3
  · by_cases h5 : 0 < count C 5
    · by_cases h6 : 0 < count C 6
      · -- all three types positive: σ is a permutation of {3,5,6}
        let t3 := Classical.choose (exists_type_of_count_pos h3)
        let t5 := Classical.choose (exists_type_of_count_pos h5)
        let t6 := Classical.choose (exists_type_of_count_pos h6)
        have ht3 : colVal (C t3) = 3 := Classical.choose_spec (exists_type_of_count_pos h3)
        have ht5 : colVal (C t5) = 5 := Classical.choose_spec (exists_type_of_count_pos h5)
        have ht6 : colVal (C t6) = 6 := Classical.choose_spec (exists_type_of_count_pos h6)
        let s3 := actType ρ (f t3) 3
        let s5 := actType ρ (f t5) 5
        let s6 := actType ρ (f t6) 6
        have hct3 : C t3 = col356 3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
        have hs3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6 := by
          have h' : colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 3 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 5 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 6 :=
            image_type_in_356 hC hC' hh t3 (Or.inl ht3)
          simpa [s3, actType, hct3] using h'
        have hct5 : C t5 = col356 5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
        have hs5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6 := by
          have h' : colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 3 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 5 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 6 :=
            image_type_in_356 hC hC' hh t5 (Or.inr (Or.inl ht5))
          simpa [s5, actType, hct5] using h'
        have hct6 : C t6 = col356 6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
        have hs6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6 := by
          have h' : colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 3 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 5 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 6 :=
            image_type_in_356 hC hC' hh t6 (Or.inr (Or.inr ht6))
          simpa [s6, actType, hct6] using h'
        have hd35 : s3 ≠ s5 := sigma_inj_on_pos hC hC' hh (Or.inl rfl) (Or.inr (Or.inl rfl)) t3 t5 ht3 ht5 (by omega)
        have hd36 : s3 ≠ s6 := sigma_inj_on_pos hC hC' hh (Or.inl rfl) (Or.inr (Or.inr rfl)) t3 t6 ht3 ht6 (by omega)
        have hd56 : s5 ≠ s6 := sigma_inj_on_pos hC hC' hh (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t5 t6 ht5 ht6 (by omega)
        have hle3 : count C 3 ≤ count C' s3 := by
          simpa [s3] using (count_le_image hC hC' hh (Or.inl rfl) t3 ht3)
        have hle5 : count C 5 ≤ count C' s5 := by
          simpa [s5] using (count_le_image hC hC' hh (Or.inr (Or.inl rfl)) t5 ht5)
        have hle6 : count C 6 ≤ count C' s6 := by
          simpa [s6] using (count_le_image hC hC' hh (Or.inr (Or.inr rfl)) t6 ht6)
        rcases perm3_cases hs3 hs5 hs6 hd35 hd36 hd56 with hperm | hperm | hperm | hperm | hperm | hperm
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          left
          rw [hEq3, hEq5, hEq6]
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          right; right; right; right; right
          rw [hEq3, hEq5, hEq6]
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          right; left
          rw [hEq3, hEq5, hEq6]
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          right; right; right; left
          rw [hEq3, hEq5, hEq6]
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          right; right; right; right; left
          rw [hEq3, hEq5, hEq6]
        · rcases hperm with ⟨hs3', hs5', hs6'⟩
          have hsumTot : count C' s3 + count C' s5 + count C' s6 = count C' 3 + count C' 5 + count C' 6 := by

            rw [hs3', hs5', hs6']

            try omega

          have hsumEq : count C 3 + count C 5 + count C 6 = count C' s3 + count C' s5 + count C' s6 := by
            omega
          have hEq3 : count C 3 = count C' s3 := by omega
          have hEq5 : count C 5 = count C' s5 := by omega
          have hEq6 : count C 6 = count C' s6 := by omega
          rw [hs3'] at hEq3
          rw [hs5'] at hEq5
          rw [hs6'] at hEq6
          right; right; left
          rw [hEq3, hEq5, hEq6]
      · -- a, b > 0, c = 0
        let t3 := Classical.choose (exists_type_of_count_pos h3)
        let t5 := Classical.choose (exists_type_of_count_pos h5)
        have ht3 : colVal (C t3) = 3 := Classical.choose_spec (exists_type_of_count_pos h3)
        have ht5 : colVal (C t5) = 5 := Classical.choose_spec (exists_type_of_count_pos h5)
        let s3 := actType ρ (f t3) 3
        let s5 := actType ρ (f t5) 5
        have hct3 : C t3 = col356 3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
        have hs3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6 := by
          have h' : colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 3 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 5 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 6 :=
            image_type_in_356 hC hC' hh t3 (Or.inl ht3)
          simpa [s3, actType, hct3] using h'
        have hct5 : C t5 = col356 5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
        have hs5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6 := by
          have h' : colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 3 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 5 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 6 :=
            image_type_in_356 hC hC' hh t5 (Or.inr (Or.inl ht5))
          simpa [s5, actType, hct5] using h'
        have hd35 : s3 ≠ s5 := sigma_inj_on_pos hC hC' hh (Or.inl rfl) (Or.inr (Or.inl rfl)) t3 t5 ht3 ht5 (by omega)
        have hle3 : count C 3 ≤ count C' s3 := by
          simpa [s3] using (count_le_image hC hC' hh (Or.inl rfl) t3 ht3)
        have hle5 : count C 5 ≤ count C' s5 := by
          simpa [s5] using (count_le_image hC hC' hh (Or.inr (Or.inl rfl)) t5 ht5)
        have hc0 : count C 6 = 0 := by omega
        rcases pair3_cases hs3 hs5 hd35 with hp | hp | hp | hp | hp | hp
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 3 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 5 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 3 := by omega
          have hEq5 : count C 5 = count C' 5 := by omega
          left
          rw [hEq3, hEq5, he6, hc0]
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 3 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 6 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq3 : count C 3 = count C' 3 := by omega
          have hEq5 : count C 5 = count C' 6 := by omega
          right; right; right; right; right
          rw [hEq3, hEq5, he5, hc0]
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 5 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 3 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 5 := by omega
          have hEq5 : count C 5 = count C' 3 := by omega
          right; left
          rw [hEq3, hEq5, he6, hc0]
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 5 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 6 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq3 : count C 3 = count C' 5 := by omega
          have hEq5 : count C 5 = count C' 6 := by omega
          right; right; right; left
          rw [hEq3, hEq5, hd0, hc0]
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 6 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 3 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq3 : count C 3 = count C' 6 := by omega
          have hEq5 : count C 5 = count C' 3 := by omega
          right; right; right; right; left
          rw [hEq3, hEq5, he5, hc0]
        · rcases hp with ⟨hs3', hs5'⟩
          have hle3' : count C 3 ≤ count C' 6 := by simpa [hs3'] using hle3
          have hle5' : count C 5 ≤ count C' 5 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 5 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq3 : count C 3 = count C' 6 := by omega
          have hEq5 : count C 5 = count C' 5 := by omega
          right; right; left
          rw [hEq3, hEq5, hd0, hc0]
    · by_cases h6 : 0 < count C 6
      · -- a, c > 0, b = 0
        let t3 := Classical.choose (exists_type_of_count_pos h3)
        let t6 := Classical.choose (exists_type_of_count_pos h6)
        have ht3 : colVal (C t3) = 3 := Classical.choose_spec (exists_type_of_count_pos h3)
        have ht6 : colVal (C t6) = 6 := Classical.choose_spec (exists_type_of_count_pos h6)
        let s3 := actType ρ (f t3) 3
        let s6 := actType ρ (f t6) 6
        have hct3 : C t3 = col356 3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
        have hct6 : C t6 = col356 6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
        have hs3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6 := by
          have h' : colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 3 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 5 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 6 :=
            image_type_in_356 hC hC' hh t3 (Or.inl ht3)
          simpa [s3, actType, hct3] using h'
        have hs6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6 := by
          have h' : colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 3 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 5 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 6 :=
            image_type_in_356 hC hC' hh t6 (Or.inr (Or.inr ht6))
          simpa [s6, actType, hct6] using h'
        have hd36 : s3 ≠ s6 := sigma_inj_on_pos hC hC' hh (Or.inl rfl) (Or.inr (Or.inr rfl)) t3 t6 ht3 ht6 (by omega)
        have hle3 : count C 3 ≤ count C' s3 := by
          simpa [s3] using (count_le_image hC hC' hh (Or.inl rfl) t3 ht3)
        have hle6 : count C 6 ≤ count C' s6 := by
          simpa [s6] using (count_le_image hC hC' hh (Or.inr (Or.inr rfl)) t6 ht6)
        have hb0 : count C 5 = 0 := by omega
        rcases pair3_cases hs3 hs6 hd36 with hp | hp | hp | hp | hp | hp
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 3 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 5 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 3 := by omega
          have hEq6 : count C 6 = count C' 5 := by omega
          right; right; right; right; right
          rw [hEq3, hb0, hEq6, he6]
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 3 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 6 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq3 : count C 3 = count C' 3 := by omega
          have hEq6 : count C 6 = count C' 6 := by omega
          left
          rw [hEq3, hb0, hEq6, he5]
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 5 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 3 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 5 := by omega
          have hEq6 : count C 6 = count C' 3 := by omega
          right; right; right; left
          rw [hEq3, hb0, hEq6, he6]
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 5 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 6 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq3 : count C 3 = count C' 5 := by omega
          have hEq6 : count C 6 = count C' 6 := by omega
          right; left
          rw [hEq3, hb0, hEq6, hd0]
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 6 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 3 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq3 : count C 3 = count C' 6 := by omega
          have hEq6 : count C 6 = count C' 3 := by omega
          right; right; left
          rw [hEq3, hb0, hEq6, he5]
        · rcases hp with ⟨hs3', hs6'⟩
          have hle3' : count C 3 ≤ count C' 6 := by simpa [hs3'] using hle3
          have hle6' : count C 6 ≤ count C' 5 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 + count C 6 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq3 : count C 3 = count C' 6 := by omega
          have hEq6 : count C 6 = count C' 5 := by omega
          right; right; right; right; left
          rw [hEq3, hb0, hEq6, hd0]
      · -- a > 0 only
        let t3 := Classical.choose (exists_type_of_count_pos h3)
        have ht3 : colVal (C t3) = 3 := Classical.choose_spec (exists_type_of_count_pos h3)
        let s3 := actType ρ (f t3) 3
        have hct3 : C t3 = col356 3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
        have hs3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6 := by
          have h' : colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 3 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 5 ∨
              colVal (rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) = 6 :=
            image_type_in_356 hC hC' hh t3 (Or.inl ht3)
          simpa [s3, actType, hct3] using h'
        have hle3 : count C 3 ≤ count C' s3 := by
          simpa [s3] using (count_le_image hC hC' hh (Or.inl rfl) t3 ht3)
        have hb0 : count C 5 = 0 := by omega
        have hc0 : count C 6 = 0 := by omega
        rcases hs3 with hs3' | hs3' | hs3'
        · have hle3' : count C 3 ≤ count C' 3 := by simpa [hs3'] using hle3
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 := by omega
          have he5 : count C' 5 = 0 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 3 := by omega
          left
          rw [hEq3, hb0, hc0, he5, he6]
        · have hle3' : count C 3 ≤ count C' 5 := by simpa [hs3'] using hle3
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hf0 : count C' 6 = 0 := by omega
          have hEq3 : count C 3 = count C' 5 := by omega
          right; left
          rw [hEq3, hb0, hc0, hd0, hf0]
        · have hle3' : count C 3 ≤ count C' 6 := by simpa [hs3'] using hle3
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 3 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have he0 : count C' 5 = 0 := by omega
          have hEq3 : count C 3 = count C' 6 := by omega
          right; right; left
          rw [hEq3, hb0, hc0, hd0, he0]
  · by_cases h5 : 0 < count C 5
    · by_cases h6 : 0 < count C 6
      · -- b, c > 0, a = 0
        let t5 := Classical.choose (exists_type_of_count_pos h5)
        let t6 := Classical.choose (exists_type_of_count_pos h6)
        have ht5 : colVal (C t5) = 5 := Classical.choose_spec (exists_type_of_count_pos h5)
        have ht6 : colVal (C t6) = 6 := Classical.choose_spec (exists_type_of_count_pos h6)
        let s5 := actType ρ (f t5) 5
        let s6 := actType ρ (f t6) 6
        have hct5 : C t5 = col356 5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
        have hct6 : C t6 = col356 6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
        have hs5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6 := by
          have h' : colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 3 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 5 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 6 :=
            image_type_in_356 hC hC' hh t5 (Or.inr (Or.inl ht5))
          simpa [s5, actType, hct5] using h'
        have hs6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6 := by
          have h' : colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 3 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 5 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 6 :=
            image_type_in_356 hC hC' hh t6 (Or.inr (Or.inr ht6))
          simpa [s6, actType, hct6] using h'
        have hd56 : s5 ≠ s6 := sigma_inj_on_pos hC hC' hh (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t5 t6 ht5 ht6 (by omega)
        have hle5 : count C 5 ≤ count C' s5 := by
          simpa [s5] using (count_le_image hC hC' hh (Or.inr (Or.inl rfl)) t5 ht5)
        have hle6 : count C 6 ≤ count C' s6 := by
          simpa [s6] using (count_le_image hC hC' hh (Or.inr (Or.inr rfl)) t6 ht6)
        have ha0 : count C 3 = 0 := by omega
        rcases pair3_cases hs5 hs6 hd56 with hp | hp | hp | hp | hp | hp
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 3 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 5 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq5 : count C 5 = count C' 3 := by omega
          have hEq6 : count C 6 = count C' 5 := by omega
          right; right; right; right; left
          rw [ha0, hEq5, hEq6, he6]
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 3 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 6 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq5 : count C 5 = count C' 3 := by omega
          have hEq6 : count C 6 = count C' 6 := by omega
          right; left
          rw [ha0, hEq5, hEq6, he5]
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 5 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 3 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq5 : count C 5 = count C' 5 := by omega
          have hEq6 : count C 6 = count C' 3 := by omega
          right; right; left
          rw [ha0, hEq5, hEq6, he6]
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 5 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 6 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq5 : count C 5 = count C' 5 := by omega
          have hEq6 : count C 6 = count C' 6 := by omega
          left
          rw [ha0, hEq5, hEq6, hd0]
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 6 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 3 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq5 : count C 5 = count C' 6 := by omega
          have hEq6 : count C 6 = count C' 3 := by omega
          right; right; right; left
          rw [ha0, hEq5, hEq6, he5]
        · rcases hp with ⟨hs5', hs6'⟩
          have hle5' : count C 5 ≤ count C' 6 := by simpa [hs5'] using hle5
          have hle6' : count C 6 ≤ count C' 5 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 + count C 6 := by omega
          have hd0 : count C' 3 = 0 := by omega
          have hEq5 : count C 5 = count C' 6 := by omega
          have hEq6 : count C 6 = count C' 5 := by omega
          right; right; right; right; right
          rw [ha0, hEq5, hEq6, hd0]
      · -- b > 0 only
        let t5 := Classical.choose (exists_type_of_count_pos h5)
        have ht5 : colVal (C t5) = 5 := Classical.choose_spec (exists_type_of_count_pos h5)
        let s5 := actType ρ (f t5) 5
        have hct5 : C t5 = col356 5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
        have hs5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6 := by
          have h' : colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 3 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 5 ∨
              colVal (rowPermute ρ (if f t5 then flipCol (C t5) else C t5)) = 6 :=
            image_type_in_356 hC hC' hh t5 (Or.inr (Or.inl ht5))
          simpa [s5, actType, hct5] using h'
        have hle5 : count C 5 ≤ count C' s5 := by
          simpa [s5] using (count_le_image hC hC' hh (Or.inr (Or.inl rfl)) t5 ht5)
        have ha0 : count C 3 = 0 := by omega
        have hc0 : count C 6 = 0 := by omega
        rcases hs5 with hs5' | hs5' | hs5'
        · have hle5' : count C 5 ≤ count C' 3 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 := by omega
          have he5 : count C' 5 = 0 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq5 : count C 5 = count C' 3 := by omega
          right; left
          rw [ha0, hc0, hEq5, he5, he6]
        · have hle5' : count C 5 ≤ count C' 5 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 := by omega
          have he3 : count C' 3 = 0 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq5 : count C 5 = count C' 5 := by omega
          left
          rw [ha0, hc0, hEq5, he3, he6]
        · have hle5' : count C 5 ≤ count C' 6 := by simpa [hs5'] using hle5
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 5 := by omega
          have he3 : count C' 3 = 0 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq5 : count C 5 = count C' 6 := by omega
          right; right; right; left
          rw [ha0, hc0, hEq5, he3, he5]
    · by_cases h6 : 0 < count C 6
      · -- c > 0 only
        let t6 := Classical.choose (exists_type_of_count_pos h6)
        have ht6 : colVal (C t6) = 6 := Classical.choose_spec (exists_type_of_count_pos h6)
        let s6 := actType ρ (f t6) 6
        have hct6 : C t6 = col356 6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
        have hs6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6 := by
          have h' : colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 3 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 5 ∨
              colVal (rowPermute ρ (if f t6 then flipCol (C t6) else C t6)) = 6 :=
            image_type_in_356 hC hC' hh t6 (Or.inr (Or.inr ht6))
          simpa [s6, actType, hct6] using h'
        have hle6 : count C 6 ≤ count C' s6 := by
          simpa [s6] using (count_le_image hC hC' hh (Or.inr (Or.inr rfl)) t6 ht6)
        have ha0 : count C 3 = 0 := by omega
        have hb0 : count C 5 = 0 := by omega
        rcases hs6 with hs6' | hs6' | hs6'
        · have hle6' : count C 6 ≤ count C' 3 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 6 := by omega
          have he5 : count C' 5 = 0 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq6 : count C 6 = count C' 3 := by omega
          right; right; left
          rw [ha0, hb0, hEq6, he5, he6]
        · have hle6' : count C 6 ≤ count C' 5 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 6 := by omega
          have he3 : count C' 3 = 0 := by omega
          have he6 : count C' 6 = 0 := by omega
          have hEq6 : count C 6 = count C' 5 := by omega
          right; right; right; right; right
          rw [ha0, hb0, hEq6, he3, he6]
        · have hle6' : count C 6 ≤ count C' 6 := by simpa [hs6'] using hle6
          have hsum : count C' 3 + count C' 5 + count C' 6 = count C 6 := by omega
          have he3 : count C' 3 = 0 := by omega
          have he5 : count C' 5 = 0 := by omega
          have hEq6 : count C 6 = count C' 6 := by omega
          left
          rw [ha0, hb0, hEq6, he3, he5]
      · -- none: all counts are zero
        have hb0 : count C 3 = 0 := by omega
        have hc0 : count C 5 = 0 := by omega
        have hd0 : count C 6 = 0 := by omega
        have hsum : count C' 3 + count C' 5 + count C' 6 = 0 := by omega
        have he0 : count C' 3 = 0 := by omega
        have hf0 : count C' 5 = 0 := by omega
        have hg0 : count C' 6 = 0 := by omega
        left
        rw [hb0, hc0, hd0, he0, hf0, hg0]
end N4Code
