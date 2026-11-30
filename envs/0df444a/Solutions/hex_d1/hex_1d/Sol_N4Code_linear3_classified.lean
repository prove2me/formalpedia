-- Prove2me | solution 1 for N4Code.linear3_classified
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:42.787414+00:00
-- url     : https://prove2.me/submissions/412bab2a-0a75-4882-8f73-5e2c46cac7e5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_e5.hex_af.Thm_N4Code_linCode_eq_of_counts
import Theorems.hex_2c.hex_18.Thm_N4Code_eq_of_count_one
import Theorems.hex_7e.hex_86.Thm_N4Code_fin3_perm_of_cover
import Theorems.hex_d3.hex_57.Thm_N4Code_rowPermute_swap23_col3
import Theorems.hex_4c.hex_b2.Thm_N4Code_rowPermute_swap23_col5
import Theorems.hex_3b.hex_26.Thm_N4Code_rowPermute_cycle_col3_col5
import Theorems.hex_3a.hex_7a.Thm_N4Code_rowPermute_cycle_col5_col6
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_9c.hex_72.Thm_N4Code_exists_col0_of_count_pos
import Theorems.hex_52.hex_4f.Thm_N4Code_rowPermute_col0
import Theorems.hex_39.hex_26.Thm_N4Code_rowPermute_refl
import Theorems.hex_e8.hex_a2.Thm_N4Code_sum_counts_eq_n


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (D : Code 3) (hlin : IsLinear D) :
    Equivalent CA D ∨ Equivalent (linearCode 1 1 1) D ∨ Equivalent (linearCode 1 2 0) D := by
  by_cases hz : count D 0 = 0
  · -- no zero columns: normalize to canonical counts
    have hEq : Equivalent D
        (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
      simpa [linCode] using (linear_equiv_linearCode D hlin hz)
    have hsum : count D 3 + count D 5 + count D 6 = 3 := linear_count_sum_eq D hlin hz
    have hcnt : (count D 3 = 1 ∧ count D 5 = 1 ∧ count D 6 = 1) ∨
        (count D 3 = 2 ∧ count D 5 = 1 ∧ count D 6 = 0) ∨
        (count D 3 = 1 ∧ count D 5 = 2 ∧ count D 6 = 0) ∨
        (count D 3 = 1 ∧ count D 5 = 0 ∧ count D 6 = 2) ∨
        (count D 3 = 2 ∧ count D 5 = 0 ∧ count D 6 = 1) ∨
        (count D 3 = 0 ∧ count D 5 = 1 ∧ count D 6 = 2) ∨
        (count D 3 = 0 ∧ count D 5 = 2 ∧ count D 6 = 1) := by
      set a := count D 3 with ha
      set b := count D 5 with hb
      set c := count D 6 with hc
      have hsum' : a + b + c = 3 := by simpa [ha, hb, hc] using hsum
      have hpos' : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c) := by
        simpa [ha, hb, hc] using hlin.2
      have h3a : a ≤ 3 := by omega
      have h3b : b ≤ 3 := by omega
      have h3c : c ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
    rcases hcnt with h111 | h210 | h120 | h102 | h201 | h012 | h021
    · -- (1,1,1)
      have hEq' : Equivalent D (linCode 1 1 1 (by omega : 1 + 1 + 1 = 3)) := by
        have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
            linCode 1 1 1 (by omega : 1 + 1 + 1 = 3) :=
          linCode_eq_of_counts h111.1 h111.2.1 h111.2.2 hsum (by omega)
        simpa [hid] using hEq
      have hid : linCode 1 1 1 (by omega : 1 + 1 + 1 = 3) = linearCode 1 1 1 := by simp [linCode]
      exact Or.inr (Or.inl (equivalent_symm (by simpa [hid] using hEq')))
    · -- (2,1,0): equivalent to C(1,2,0) via the swaps (2,1,0)~(2,0,1)~(1,0,2)~(1,2,0)
      have hsum1 : 2 + 0 + 1 = 3 := by omega
      have hsum2 : 1 + 0 + 2 = 3 := by omega
      have hsum3 : 1 + 2 + 0 = 3 := by omega
      have hEq' : Equivalent D (linCode 1 2 0 hsum3) := by
        have e0 : Equivalent D (linCode 2 1 0 (by omega : 2 + 1 + 0 = 3)) := by
          have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
              linCode 2 1 0 (by omega : 2 + 1 + 0 = 3) :=
            linCode_eq_of_counts h210.1 h210.2.1 h210.2.2 hsum (by omega)
          simpa [hid] using hEq
        have e1 : Equivalent (linCode 2 1 0 (by omega : 2 + 1 + 0 = 3)) (linCode 2 0 1 hsum1) :=
          linCode_swap23_equiv (by omega : 2 + 1 + 0 = 3) hsum1
        have e2 : Equivalent (linCode 2 0 1 hsum1) (linCode 1 0 2 hsum2) :=
          linCode_swap13_equiv hsum1 hsum2
        have e3 : Equivalent (linCode 1 0 2 hsum2) (linCode 1 2 0 hsum3) :=
          linCode_swap23_equiv hsum2 hsum3
        exact equivalent_trans (equivalent_trans (equivalent_trans e0 e1) e2) e3
      have hid : linCode 1 2 0 hsum3 = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
    · -- (1,2,0)
      have hEq' : Equivalent D (linCode 1 2 0 (by omega : 1 + 2 + 0 = 3)) := by
        have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
            linCode 1 2 0 (by omega : 1 + 2 + 0 = 3) :=
          linCode_eq_of_counts h120.1 h120.2.1 h120.2.2 hsum (by omega)
        simpa [hid] using hEq
      have hid : linCode 1 2 0 (by omega : 1 + 2 + 0 = 3) = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
    · -- (1,0,2): (1,0,2) ~ (1,2,0) via swap23
      have hsum' : 1 + 2 + 0 = 3 := by omega
      have hEq' : Equivalent D (linCode 1 2 0 hsum') := by
        have e0 : Equivalent D (linCode 1 0 2 (by omega : 1 + 0 + 2 = 3)) := by
          have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
              linCode 1 0 2 (by omega : 1 + 0 + 2 = 3) :=
            linCode_eq_of_counts h102.1 h102.2.1 h102.2.2 hsum (by omega)
          simpa [hid] using hEq
        exact equivalent_trans e0 (linCode_swap23_equiv (by omega : 1 + 0 + 2 = 3) hsum')
      have hid : linCode 1 2 0 hsum' = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
    · -- (2,0,1): (2,0,1) ~ (1,0,2) ~ (1,2,0)
      have hsum1 : 1 + 0 + 2 = 3 := by omega
      have hsum2 : 1 + 2 + 0 = 3 := by omega
      have hEq' : Equivalent D (linCode 1 2 0 hsum2) := by
        have e0 : Equivalent D (linCode 2 0 1 (by omega : 2 + 0 + 1 = 3)) := by
          have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
              linCode 2 0 1 (by omega : 2 + 0 + 1 = 3) :=
            linCode_eq_of_counts h201.1 h201.2.1 h201.2.2 hsum (by omega)
          simpa [hid] using hEq
        have e1 : Equivalent (linCode 2 0 1 (by omega : 2 + 0 + 1 = 3)) (linCode 1 0 2 hsum1) :=
          linCode_swap13_equiv (by omega : 2 + 0 + 1 = 3) hsum1
        exact equivalent_trans (equivalent_trans e0 e1) (linCode_swap23_equiv hsum1 hsum2)
      have hid : linCode 1 2 0 hsum2 = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
    · -- (0,1,2): (0,1,2) ~ (0,2,1) ~ (1,2,0)
      have hsum1 : 0 + 2 + 1 = 3 := by omega
      have hsum2 : 1 + 2 + 0 = 3 := by omega
      have hEq' : Equivalent D (linCode 1 2 0 hsum2) := by
        have e0 : Equivalent D (linCode 0 1 2 (by omega : 0 + 1 + 2 = 3)) := by
          have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
              linCode 0 1 2 (by omega : 0 + 1 + 2 = 3) :=
            linCode_eq_of_counts h012.1 h012.2.1 h012.2.2 hsum (by omega)
          simpa [hid] using hEq
        have e1 : Equivalent (linCode 0 1 2 (by omega : 0 + 1 + 2 = 3)) (linCode 0 2 1 hsum1) :=
          linCode_swap23_equiv (by omega : 0 + 1 + 2 = 3) hsum1
        exact equivalent_trans (equivalent_trans e0 e1) (linCode_swap13_equiv hsum1 hsum2)
      have hid : linCode 1 2 0 hsum2 = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
    · -- (0,2,1): (0,2,1) ~ (1,2,0) via swap13
      have hsum' : 1 + 2 + 0 = 3 := by omega
      have hEq' : Equivalent D (linCode 1 2 0 hsum') := by
        have e0 : Equivalent D (linCode 0 2 1 (by omega : 0 + 2 + 1 = 3)) := by
          have hid : linCode (count D 3) (count D 5) (count D 6) hsum =
              linCode 0 2 1 (by omega : 0 + 2 + 1 = 3) :=
            linCode_eq_of_counts h021.1 h021.2.1 h021.2.2 hsum (by omega)
          simpa [hid] using hEq
        exact equivalent_trans e0 (linCode_swap13_equiv (by omega : 0 + 2 + 1 = 3) hsum')
      have hid : linCode 1 2 0 hsum' = linearCode 1 2 0 := by simp [linCode]
      exact Or.inr (Or.inr (equivalent_symm (by simpa [hid] using hEq')))
  · -- zero columns: the two nonzero columns are of two distinct types 3,5,6,
    -- hence the code is equivalent to C_A = (col3, col5, col0)
    have hcnt0 : count D 0 = 1 := by
      by_contra h
      have h2 : 2 ≤ count D 0 := by omega
      have hle : count D 3 + count D 5 + count D 6 ≤ 1 := by
        have hsumAll := sum_counts_eq_n D
        have hzeros : ∀ i : ℕ, i ∉ ({0, 3, 5, 6} : Finset ℕ) → count D i = 0 := by
          intro i hi
          by_contra hc
          have hpos : 0 < count D i := Nat.pos_of_ne_zero hc
          rcases Finset.card_pos.mp (by rw [← count_eq_card D i]; exact hpos) with ⟨t, ht⟩
          have hci : colVal (D t) = i := (Finset.mem_filter.mp ht).2
          rcases hlin.1 t with h0 | h3 | h5 | h6
          · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
          · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
          · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
          · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        have hsum' : (∑ i ∈ Finset.Icc 0 15, count D i) =
            count D 0 + (count D 3 + (count D 5 + count D 6)) := by
          have hS : ({0, 3, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by
            intro x hx
            simp at hx ⊢
            omega
          have hcomp : (∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count D i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            exact hzeros i (Finset.mem_sdiff.mp hi).2
          have hsplit : (∑ i ∈ Finset.Icc 0 15, count D i) =
              (∑ i ∈ ({0, 3, 5, 6} : Finset ℕ), count D i) +
                ∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count D i := by
            rw [← Finset.sum_sdiff hS]
            rw [add_comm]
          rw [hsplit, hcomp, add_zero]
          simp [Finset.sum_insert]
        omega
      rcases hlin.2 with h35 | h36 | h56
      · have : 2 ≤ count D 3 + count D 5 := by omega
        omega
      · have : 2 ≤ count D 3 + count D 6 := by omega
        omega
      · have : 2 ≤ count D 5 + count D 6 := by omega
        omega
    have hsum : count D 3 + count D 5 + count D 6 = 2 := by
      have hsumAll := sum_counts_eq_n D
      have hzeros : ∀ i : ℕ, i ∉ ({0, 3, 5, 6} : Finset ℕ) → count D i = 0 := by
        intro i hi
        by_contra hc
        have hpos : 0 < count D i := Nat.pos_of_ne_zero hc
        rcases Finset.card_pos.mp (by rw [← count_eq_card D i]; exact hpos) with ⟨t, ht⟩
        have hci : colVal (D t) = i := (Finset.mem_filter.mp ht).2
        rcases hlin.1 t with h0 | h3 | h5 | h6
        · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
      have hsum' : (∑ i ∈ Finset.Icc 0 15, count D i) =
          count D 0 + (count D 3 + (count D 5 + count D 6)) := by
        have hS : ({0, 3, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by
          intro x hx
          simp at hx ⊢
          omega
        have hcomp : (∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count D i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact hzeros i (Finset.mem_sdiff.mp hi).2
        have hsplit : (∑ i ∈ Finset.Icc 0 15, count D i) =
            (∑ i ∈ ({0, 3, 5, 6} : Finset ℕ), count D i) +
              ∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count D i := by
          rw [← Finset.sum_sdiff hS]
          rw [add_comm]
        rw [hsplit, hcomp, add_zero]
        simp [Finset.sum_insert]
      omega
    have hcnt : (count D 3 = 1 ∧ count D 5 = 1 ∧ count D 6 = 0) ∨
        (count D 3 = 1 ∧ count D 5 = 0 ∧ count D 6 = 1) ∨
        (count D 3 = 0 ∧ count D 5 = 1 ∧ count D 6 = 1) := by
      set a := count D 3 with ha
      set b := count D 5 with hb
      set c := count D 6 with hc
      have hsum' : a + b + c = 2 := by simpa [ha, hb, hc] using hsum
      have hpos' : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c) := by
        simpa [ha, hb, hc] using hlin.2
      have h3a : a ≤ 2 := by omega
      have h3b : b ≤ 2 := by omega
      have h3c : c ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
    rcases hcnt with h110 | h101 | h011
    · -- types (3,5): D ~ C_A directly (columns col0, col3, col5)
      rcases exists_col0_of_count_pos D (by omega : 1 ≤ count D 0) with ⟨t0, ht0⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 3 := by rw [h110.1]; omega
        rw [← count_eq_card D 3]
        exact this) with ⟨t1, ht1⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 5 := by rw [h110.2.1]; omega
        rw [← count_eq_card D 5]
        exact this) with ⟨t2, ht2⟩
      have ht1' : colVal (D t1) = 3 := (Finset.mem_filter.mp ht1).2
      have ht2' : colVal (D t2) = 5 := (Finset.mem_filter.mp ht2).2
      have ht1c : D t1 = col3 := (colVal_eq_three_iff_col3 (D t1)).mp ht1'
      have ht2c : D t2 = col5 := (colVal_eq_five_iff_col5 (D t2)).mp ht2'
      have ht0c : D t0 = col0 := ht0
      -- the three positions are distinct and cover Fin 3
      have hdist12 : t1 ≠ t2 := by
        intro h
        subst t2
        have hc : col3 = col5 := by
          rw [← ht1c, ← ht2c]
        have h3 : colVal col3 = 3 := by decide
        have h5 : colVal col5 = 5 := by decide
        omega
      have hdist01 : t1 ≠ t0 := by
        intro h
        subst t0
        have hc : col3 = col0 := by
          rw [← ht1c, ← ht0c]
        have hv : colVal col3 = 0 := by rw [hc]; decide
        have h3 : colVal col3 = 3 := by decide
        omega
      have hdist02 : t2 ≠ t0 := by
        intro h
        subst t0
        have hc : col5 = col0 := by
          rw [← ht2c, ← ht0c]
        have hv : colVal col5 = 0 := by rw [hc]; decide
        have h5 : colVal col5 = 5 := by decide
        omega
      have hcover : ∀ u : Fin 3, u = t1 ∨ u = t2 ∨ u = t0 := by
        intro u
        have hcu := hlin.1 u
        by_cases hz : colVal (D u) = 0
        · right; right
          exact eq_of_count_one hcnt0 hz (by rw [ht0c]; decide)
        · -- u has a nonzero type — u is t1 or t2 (the only nonzero positions)
          rcases hcu with h0 | h3 | h5 | h6
          · exfalso; exact hz h0
          · -- type 3: u = t1 (count 3 = 1)
            left
            have : u = t1 := eq_of_count_one h110.1 h3 ht1'
            exact this
          · -- type 5: u = t2
            right; left
            have : u = t2 := eq_of_count_one h110.2.1 h5 ht2'
            exact this
          · exfalso
            -- count 6 = 0 but u has type 6
            have hc6 : count D 6 = 0 := h110.2.2
            have hmem : u ∈ Finset.univ.filter fun t : Fin 3 => colVal (D t) = 6 := by simp [h6]
            have hpos : 0 < (Finset.univ.filter fun t : Fin 3 => colVal (D t) = 6).card :=
              Finset.card_pos.mpr ⟨u, hmem⟩
            rw [count_eq_card D 6] at hc6
            omega
      -- build the equivalence via the position permutation
      rcases fin3_perm_of_cover hcover hdist12 hdist01 hdist02 with ⟨p, hp0, hp1, hp2⟩
      refine Or.inl ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
      intro u
      fin_cases u
      · simp [hp0, CA, ht1c, rowPermute_refl]
      · simp [hp1, CA, ht2c, rowPermute_refl]
      · simp [hp2, CA, ht0c, rowPermute_refl]
    · -- types (3,6): the row swap (2 3) maps col6 → col5 and fixes col3
      rcases exists_col0_of_count_pos D (by omega : 1 ≤ count D 0) with ⟨t0, ht0⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 3 := by rw [h101.1]; omega
        rw [← count_eq_card D 3]
        exact this) with ⟨t1, ht1⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 6 := by rw [h101.2.2]; omega
        rw [← count_eq_card D 6]
        exact this) with ⟨t2, ht2⟩
      have ht1' : colVal (D t1) = 3 := (Finset.mem_filter.mp ht1).2
      have ht2' : colVal (D t2) = 6 := (Finset.mem_filter.mp ht2).2
      have ht1c : D t1 = col3 := (colVal_eq_three_iff_col3 (D t1)).mp ht1'
      have ht2c : D t2 = col6 := (colVal_eq_six_iff_col6 (D t2)).mp ht2'
      have ht0c : D t0 = col0 := ht0
      have hdist12 : t1 ≠ t2 := by
        intro h
        subst t2
        have hc : col3 = col6 := by
          rw [← ht1c, ← ht2c]
        have h3 : colVal col3 = 3 := by decide
        have h6 : colVal col6 = 6 := by decide
        omega
      have hdist01 : t1 ≠ t0 := by
        intro h
        subst t0
        have hc : col3 = col0 := by
          rw [← ht1c, ← ht0c]
        have hv : colVal col3 = 0 := by rw [hc]; decide
        have h3 : colVal col3 = 3 := by decide
        omega
      have hdist02 : t2 ≠ t0 := by
        intro h
        subst t0
        have hc : col6 = col0 := by
          rw [← ht2c, ← ht0c]
        have hv : colVal col6 = 0 := by rw [hc]; decide
        have h6 : colVal col6 = 6 := by decide
        omega
      have hcover : ∀ u : Fin 3, u = t1 ∨ u = t2 ∨ u = t0 := by
        intro u
        have hcu := hlin.1 u
        by_cases hz : colVal (D u) = 0
        · right; right
          exact eq_of_count_one hcnt0 hz (by rw [ht0c]; decide)
        · rcases hcu with h0 | h3 | h5 | h6
          · exfalso; exact hz h0
          · left
            have : u = t1 := eq_of_count_one h101.1 h3 ht1'
            exact this
          · exfalso
            -- count 5 = 0 but u has type 5
            have hc5 : count D 5 = 0 := h101.2.1
            have hmem : u ∈ Finset.univ.filter fun t : Fin 3 => colVal (D t) = 5 := by simp [h5]
            have hpos : 0 < (Finset.univ.filter fun t : Fin 3 => colVal (D t) = 5).card :=
              Finset.card_pos.mpr ⟨u, hmem⟩
            rw [count_eq_card D 5] at hc5
            omega
          · right; left
            have : u = t2 := eq_of_count_one h101.2.2 h6 ht2'
            exact this
      rcases fin3_perm_of_cover hcover hdist12 hdist01 hdist02 with ⟨p, hp0, hp1, hp2⟩
      refine Or.inl ⟨Equiv.swap (2 : Fin 4) (3 : Fin 4), p, fun _ => false, ?_⟩
      intro u
      fin_cases u
      · simp [hp0, CA, ht1c, rowPermute_swap23_col3]
      · simp [hp1, CA, ht2c, rowPermute_swap23_col5]
      · simp [hp2, CA, ht0c, rowPermute_col0]
    · -- types (5,6): the row swap (1 3) maps col6 → col3 and fixes col5
      rcases exists_col0_of_count_pos D (by omega : 1 ≤ count D 0) with ⟨t0, ht0⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 5 := by rw [h011.2.1]; omega
        rw [← count_eq_card D 5]
        exact this) with ⟨t1, ht1⟩
      rcases Finset.card_pos.mp (by
        have : 0 < count D 6 := by rw [h011.2.2]; omega
        rw [← count_eq_card D 6]
        exact this) with ⟨t2, ht2⟩
      have ht1' : colVal (D t1) = 5 := (Finset.mem_filter.mp ht1).2
      have ht2' : colVal (D t2) = 6 := (Finset.mem_filter.mp ht2).2
      have ht1c : D t1 = col5 := (colVal_eq_five_iff_col5 (D t1)).mp ht1'
      have ht2c : D t2 = col6 := (colVal_eq_six_iff_col6 (D t2)).mp ht2'
      have ht0c : D t0 = col0 := ht0
      have hdist12 : t1 ≠ t2 := by
        intro h
        subst t2
        have hc : col5 = col6 := by
          rw [← ht1c, ← ht2c]
        have h5 : colVal col5 = 5 := by decide
        have h6 : colVal col6 = 6 := by decide
        omega
      have hdist01 : t1 ≠ t0 := by
        intro h
        subst t0
        have hc : col5 = col0 := by
          rw [← ht1c, ← ht0c]
        have hv : colVal col5 = 0 := by rw [hc]; decide
        have h5 : colVal col5 = 5 := by decide
        omega
      have hdist02 : t2 ≠ t0 := by
        intro h
        subst t0
        have hc : col6 = col0 := by
          rw [← ht2c, ← ht0c]
        have hv : colVal col6 = 0 := by rw [hc]; decide
        have h6 : colVal col6 = 6 := by decide
        omega
      have hcover : ∀ u : Fin 3, u = t1 ∨ u = t2 ∨ u = t0 := by
        intro u
        have hcu := hlin.1 u
        by_cases hz : colVal (D u) = 0
        · right; right
          exact eq_of_count_one hcnt0 hz (by rw [ht0c]; decide)
        · rcases hcu with h0 | h3 | h5 | h6
          · exfalso; exact hz h0
          · exfalso
            -- count 3 = 0 but u has type 3
            have hc3 : count D 3 = 0 := h011.1
            have hmem : u ∈ Finset.univ.filter fun t : Fin 3 => colVal (D t) = 3 := by simp [h3]
            have hpos : 0 < (Finset.univ.filter fun t : Fin 3 => colVal (D t) = 3).card :=
              Finset.card_pos.mpr ⟨u, hmem⟩
            rw [count_eq_card D 3] at hc3
            omega
          · left
            have : u = t1 := eq_of_count_one h011.2.1 h5 ht1'
            exact this
          · right; left
            have : u = t2 := eq_of_count_one h011.2.2 h6 ht2'
            exact this
      rcases fin3_perm_of_cover hcover hdist12 hdist01 hdist02 with ⟨p, hp0, hp1, hp2⟩
      refine Or.inl ⟨(Equiv.swap (1 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4)), p, fun _ => false, ?_⟩
      intro u
      fin_cases u
      · simp [hp0, CA, ht1c, rowPermute_cycle_col3_col5]
      · simp [hp1, CA, ht2c, rowPermute_cycle_col5_col6]
      · simp [hp2, CA, ht0c, rowPermute_col0]
end N4Code
