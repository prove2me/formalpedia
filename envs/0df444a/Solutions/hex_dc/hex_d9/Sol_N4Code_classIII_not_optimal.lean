-- Prove2me | solution 1 for N4Code.classIII_not_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:54.558753+00:00
-- url     : https://prove2.me/submissions/69d38ad1-a054-4286-a23d-2ef7c7ffc439

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_64.hex_15.Thm_N4Code_linear_zero_count_not_optimal
import Theorems.hex_9c.hex_df.Thm_N4Code_noStrict_of_equal
import Theorems.hex_fb.hex_97.Thm_N4Code_count_zero_of_13567
import Theorems.hex_6d.hex_5f.Thm_N4Code_Columns07_of_types_13567
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_47.hex_c8.Thm_N4Code_count_ge_two_of_two
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc
import Theorems.hex_a1.hex_7e.Thm_N4Code_count_two_four_zero_of_13567
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_2f.hex_69.Thm_N4Code_exists_col7_of_count_pos
import Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_3a.hex_53.Thm_N4Code_one_bit_flip
import Theorems.hex_3b.hex_d3.Thm_N4Code_two_bit_flip
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : 3 < n) {C : Code n} (h : ClassIII C)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) : False := by
  rcases h with ⟨htot, hpar⟩
  have hodd : Odd n := by
    rcases hpar with hA | hB
    · rcases hA with ⟨h1, _h7, _h6, h3e, h5o⟩
      rcases h3e with ⟨a, ha⟩
      rcases h5o with ⟨b, hb⟩
      have hcnt : count C 1 + count C 3 + count C 5 + count C 6 + count C 7 = n := by
        unfold totalCounts at htot
        simp [Finset.sum_insert] at htot
        omega
      refine ⟨a + b + 1, ?_⟩
      omega
    · rcases hB with ⟨h1, _h5, _h7, h3o, h6o⟩
      rcases h3o with ⟨a, ha⟩
      rcases h6o with ⟨b, hb⟩
      have hcnt : count C 1 + count C 3 + count C 5 + count C 6 + count C 7 = n := by
        unfold totalCounts at htot
        simp [Finset.sum_insert] at htot
        omega
      refine ⟨a + b + 1, ?_⟩
      omega
  have h07 : Columns07 C := Columns07_of_types_13567 C htot
  have h24 : count C 2 = 0 ∧ count C 4 = 0 := count_two_four_zero_of_13567 C htot
  rcases hpar with hA | hB
  · -- Class-III-a: |1|=|7|=1, |6|=0, |3| even, |5| odd
    rcases hA with ⟨h1eq, h7eq, h6eq, _h3e, h5o⟩
    have h1ge : 1 ≤ count C 1 := by rw [h1eq]
    rcases exists_col1_of_count_pos C h1ge with ⟨t1, ht1⟩
    have h7ge : 1 ≤ count C 7 := by rw [h7eq]
    rcases exists_col7_of_count_pos C h7ge with ⟨t2, ht7⟩
    have htne : t1 ≠ t2 := by
      intro h
      have hv1 : colVal (C t1) = 1 := by rw [ht1]; decide
      have hv7 : colVal (C t2) = 7 := by rw [ht7]; decide
      rw [h] at hv1
      omega
    let C1 : Code n := replaceColumn C t1 col3
    let L : Code n := replaceColumn C1 t2 col5
    have h3' : L t1 = col3 := by simp [L, C1, replaceColumn, htne]
    have h5' : L t2 = col5 := by simp [L, C1, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t1 → u ≠ t2 → L u = C u := by
      intro u hu1 hu2
      simp [L, C1, replaceColumn, hu1, hu2]
    have hflip := two_bit_flip C L t1 t2 htne ht1 ht7 h3' h5' hsame h07
    have heq : UniversalEqual L C :=
      (hflip.2.1).mpr ⟨h1eq, h7eq, h24.1, h24.2, h6eq, Or.inr h5o⟩
    have hnoStrictL : ∀ D : Code n, UniversalStrictBetter D L → False :=
      noStrict_of_equal heq hnoStrict
    have hz0 : count L 0 = 0 := by
      have hc0C : count C 0 = 0 := count_zero_of_13567 C htot
      have hc1 : count C1 0 = count C 0 :=
        count_replace_eq C t1 col3 0 (by rw [ht1]; decide) (by decide)
      have hc2 : count L 0 = count C1 0 :=
        count_replace_eq C1 t2 col5 0 (by
          have hcv : colVal (C1 t2) = 7 := by
            change colVal (if t2 = t1 then col3 else C t2) = 7
            rw [if_neg (Ne.symm htne)]
            rw [ht7]
            decide
          omega) (by decide)
      rw [hc2, hc1, hc0C]
    have hc3L : count L 3 = count C 3 + 1 := by
      have hc1' : count C1 3 = count C 3 + 1 :=
        count_replace_inc C t1 col3 3 (by rw [ht1]; decide) (by decide)
      have hc2' : count L 3 = count C1 3 :=
        count_replace_eq C1 t2 col5 3 (by
          have hcv : colVal (C1 t2) = 7 := by
            change colVal (if t2 = t1 then col3 else C t2) = 7
            rw [if_neg (Ne.symm htne)]
            rw [ht7]
            decide
          omega) (by decide)
      rw [hc2', hc1']
    have hc5L : count L 5 = count C 5 + 1 := by
      have hc1' : count C1 5 = count C 5 :=
        count_replace_eq C t1 col3 5 (by rw [ht1]; decide) (by decide)
      have hc2' : count L 5 = count C1 5 + 1 :=
        count_replace_inc C1 t2 col5 5 (by
          have hcv : colVal (C1 t2) = 7 := by
            change colVal (if t2 = t1 then col3 else C t2) = 7
            rw [if_neg (Ne.symm htne)]
            rw [ht7]
            decide
          omega) (by decide)
      rw [hc2', hc1']
    have hc6L : count L 6 = 0 := by
      have hc1' : count C1 6 = count C 6 :=
        count_replace_eq C t1 col3 6 (by rw [ht1]; decide) (by decide)
      have hc2' : count L 6 = count C1 6 :=
        count_replace_eq C1 t2 col5 6 (by
          have hcv : colVal (C1 t2) = 7 := by
            change colVal (if t2 = t1 then col3 else C t2) = 7
            rw [if_neg (Ne.symm htne)]
            rw [ht7]
            decide
          omega) (by decide)
      rw [hc2', hc1', h6eq]
    have hlinL : IsLinear L := by
      constructor
      · intro t
        by_cases ht1' : t = t1
        · subst t
          have hcu : L t1 = col3 := by simp [L, C1, replaceColumn, htne]
          rw [hcu]
          right; left; decide
        · by_cases ht2' : t = t2
          · subst t
            have hcu : L t2 = col5 := by simp [L, C1, replaceColumn]
            rw [hcu]
            right; right; left; decide
          · have hcu : L t = C t := by simp [L, C1, replaceColumn, ht1', ht2']
            have hm := colVal_mem_of_totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) htot t
            simp [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h3 | h5 | h6 | h7
            · exfalso
              have hge2 : 2 ≤ count C 1 := count_ge_two_of_two C 1 t1 t (Ne.symm ht1') (by rw [ht1]; decide) h1
              omega
            · right; left; rw [hcu, h3]
            · right; right; left; rw [hcu, h5]
            · right; right; right; rw [hcu, h6]
            · exfalso
              have hge2 : 2 ≤ count C 7 := count_ge_two_of_two C 7 t2 t (Ne.symm ht2') (by rw [ht7]; decide) h7
              omega
      · left; constructor
        · rw [hc3L]; omega
        · have h5 : 1 ≤ count C 5 := by rcases h5o with ⟨m, hm⟩; omega
          rw [hc5L]; omega
    have hsumLin : count L 3 + count L 5 + count L 6 = n :=
      linear_count_sum_eq L hlinL hz0
    have hpos : (0 < count L 3 ∧ 0 < count L 5) ∨ (0 < count L 3 ∧ 0 < count L 6) ∨
        (0 < count L 5 ∧ 0 < count L 6) := by
      left; constructor
      · rw [hc3L]; omega
      · rw [hc5L]; omega
    rcases linear_zero_count_not_optimal hn hodd hsumLin hpos (Or.inr hc6L) with ⟨O, _hlinO, hdom⟩
    have hEqLin := linear_equiv_linearCode L hlinL hz0
    have hdomL : UniversalStrictBetter O L := by
      have hU : UniversalEqual (linCode (count L 3) (count L 5) (count L 6) hsumLin) L :=
        universalEqual_of_equivalent L (linCode (count L 3) (count L 5) (count L 6) hsumLin) hEqLin
      exact universalStrictBetter_of_eq_left hdom hU
    exact hnoStrictL O hdomL

  · -- Class-III-b: |1|=1, |5|=|7|=0, |3|,|6| odd
    rcases hB with ⟨h1eq, h5eq, h7eq, h3o, h6o⟩
    have h1ge : 1 ≤ count C 1 := by rw [h1eq]
    rcases exists_col1_of_count_pos C h1ge with ⟨t1, ht1⟩
    let L : Code n := replaceColumn C t1 col3
    have hcol : L t1 = col3 := by simp [L, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t1 → L u = C u := by
      intro u hu
      simp [L, replaceColumn, hu]
    have heven : Even (hammingDist (row2 C) (row3 C)) := by
      rw [hammingDist_row2_row3_eq C h07]
      rcases h6o with ⟨b, hb⟩
      refine ⟨b + 1, ?_⟩
      omega
    have hflip := one_bit_flip C L t1 ht1 hcol hsame heven h07
    have heq : UniversalEqual L C :=
      (hflip.2).mpr (Or.inr (Or.inl ⟨h1eq, h24.1, h24.2, h5eq, h7eq, h3o, h6o⟩))
    have hnoStrictL : ∀ D : Code n, UniversalStrictBetter D L → False :=
      noStrict_of_equal heq hnoStrict
    have hz0 : count L 0 = 0 := by
      have hc0C : count C 0 = 0 := count_zero_of_13567 C htot
      have hc1 : count L 0 = count C 0 :=
        count_replace_eq C t1 col3 0 (by rw [ht1]; decide) (by decide)
      rw [hc1, hc0C]
    have hc3L : count L 3 = count C 3 + 1 :=
      count_replace_inc C t1 col3 3 (by rw [ht1]; decide) (by decide)
    have hc5L : count L 5 = 0 := by
      have hc := count_replace_eq C t1 col3 5 (by rw [ht1]; decide) (by decide)
      rw [hc, h5eq]
    have hc6L : count L 6 = count C 6 :=
      count_replace_eq C t1 col3 6 (by rw [ht1]; decide) (by decide)
    have hlinL : IsLinear L := by
      constructor
      · intro t
        by_cases ht1' : t = t1
        · subst t
          have hcu : L t1 = col3 := by simp [L, replaceColumn]
          rw [hcu]
          right; left; decide
        · have hcu : L t = C t := by simp [L, replaceColumn, ht1']
          have hm := colVal_mem_of_totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) htot t
          simp [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h3 | h5 | h6 | h7
          · exfalso
            have hge2 : 2 ≤ count C 1 := count_ge_two_of_two C 1 t1 t (Ne.symm ht1') (by rw [ht1]; decide) h1
            omega
          · right; left; rw [hcu, h3]
          · exfalso
            have hp : 1 ≤ count C 5 := count_pos_of_colVal C t h5
            omega
          · right; right; right; rw [hcu, h6]
          · exfalso
            have hp7 : 1 ≤ count C 7 := count_pos_of_colVal C t h7
            omega
      · right; left; constructor
        · rw [hc3L]; omega
        · rw [hc6L]
          have h6 : 1 ≤ count C 6 := by rcases h6o with ⟨m, hm⟩; omega
          omega
    have hsumLin : count L 3 + count L 5 + count L 6 = n :=
      linear_count_sum_eq L hlinL hz0
    have hpos : (0 < count L 3 ∧ 0 < count L 5) ∨ (0 < count L 3 ∧ 0 < count L 6) ∨
        (0 < count L 5 ∧ 0 < count L 6) := by
      right; left; constructor
      · rw [hc3L]; omega
      · rw [hc6L]
        have h6 : 1 ≤ count C 6 := by rcases h6o with ⟨m, hm⟩; omega
        omega
    rcases linear_zero_count_not_optimal hn hodd hsumLin hpos (Or.inl hc5L) with ⟨O, _hlinO, hdom⟩
    have hEqLin := linear_equiv_linearCode L hlinL hz0
    have hdomL : UniversalStrictBetter O L := by
      have hU : UniversalEqual (linCode (count L 3) (count L 5) (count L 6) hsumLin) L :=
        universalEqual_of_equivalent L (linCode (count L 3) (count L 5) (count L 6) hsumLin) hEqLin
      exact universalStrictBetter_of_eq_left hdom hU
    exact hnoStrictL O hdomL
end N4Code
