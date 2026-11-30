-- Prove2me | solution 1 for N4Code.class1_psi_nonneg_c3one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:12.109523+00:00
-- url     : https://prove2.me/submissions/1d04828d-2a0b-4a54-a18a-d6394fe1ea69

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_66.hex_68.Thm_N4Code_class1_alpha5_eq_zero_c3one
import Theorems.hex_55.hex_6b.Thm_N4Code_alpha5_c3one_le_of2
import Theorems.hex_10.hex_a5.Thm_N4Code_alpha5_c3one_le_of4
import Theorems.hex_7e.hex_fa.Thm_N4Code_class1_alpha3_cum_ge_sa5
import Theorems.hex_ab.hex_db.Thm_N4Code_class1_of2_le_sa5
import Theorems.hex_78.hex_bc.Thm_N4Code_class1_of4_le_sa6
import Theorems.hex_37.hex_77.Thm_N4Code_class1_alpha3_cum_ge_sa5_add_sa6

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (hodd5 : Odd (count C 5)) :
    Psi C t d ≥ 0 := by
  have hodd3 : Odd (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
  have hodd6 : Odd (count C 6) := by
    rw [← Nat.not_even_iff_odd]
    intro he6
    have hodd3' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3)
    exact hodd3' (hpar36.mpr he6)
  have hn4 : 4 ≤ n := by
    have hc1ge : 1 ≤ count C 1 := by rcases hodd1 with ⟨k, hk⟩; omega
    have hc3ge : 1 ≤ count C 3 := by rw [h3]
    have hc5ge : 1 ≤ count C 5 := by rcases hodd5 with ⟨k, hk⟩; omega
    have hc6ge : 1 ≤ count C 6 := by rcases hodd6 with ⟨k, hk⟩; omega
    have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
      calc
        count C 1 + count C 3 + count C 5 + count C 6
            = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
              simp [Finset.sum_insert]
              omega
        _ = n := htotal
    omega
  by_cases hlow : d ≤ n / 2 - 1
  · unfold Psi
    have hsum5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hile : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
      have hne1 : i ≠ n / 2 - 1 := by omega
      have hne2 : i ≠ n / 2 := by omega
      exact class1_alpha5_eq_zero_c3one C t i htypes hcol h3 hpar36 hpar53 htotal ⟨hne1, hne2⟩
    have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) = 0 := by
      exact_mod_cast hsum5
    rw [h5z]
    simp
    exact_mod_cast (Nat.zero_le (∑ i ∈ Finset.Icc 1 d, alpha3 C t i))
  · have hdge : n / 2 ≤ d := by omega
    by_cases hmid : d = n / 2
    · have hsum5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) =
          alpha5 C t (n / 2 - 1) := by
        rw [hmid]
        refine Finset.sum_eq_single (a := n / 2 - 1) ?_ ?_
        · intro i hi hne
          have hile : i ≤ n / 2 - 1 := (Finset.mem_Icc.mp hi).2
          have hne2 : i ≠ n / 2 := by omega
          exact class1_alpha5_eq_zero_c3one C t i htypes hcol h3 hpar36 hpar53 htotal ⟨hne, hne2⟩
        · intro hnotmem
          have hmem : n / 2 - 1 ∈ Finset.Icc 0 (n / 2 - 1) := by
            rw [Finset.mem_Icc]
            omega
          exact (hnotmem hmem).elim
      have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) =
          (alpha5 C t (n / 2 - 1) : ℤ) := by exact_mod_cast hsum5
      unfold Psi
      rw [h5z]
      have hge : (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥ alpha5 C t (n / 2 - 1) :=
        le_trans (le_trans (alpha5_c3one_le_of2 C t htypes hcol h3 hpar36 hpar53 htotal hodd1 hodd5)
          (class1_of2_le_sa5 C))
          (class1_alpha3_cum_ge_sa5 C t d htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd5 hdge)
      exact sub_nonneg.mpr (by exact_mod_cast hge)
    · have hdge6 : n / 2 + 1 ≤ d := by omega
      have hsum5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) =
          alpha5 C t (n / 2 - 1) + alpha5 C t (n / 2) := by
        have hsub : ({n / 2 - 1, n / 2} : Finset ℕ) ⊆ Finset.Icc 0 (d - 1) := by
          intro i hi
          simp at hi
          rcases hi with hi | hi
          · subst i
            rw [Finset.mem_Icc]
            omega
          · subst i
            rw [Finset.mem_Icc]
            omega
        have hvan : ∀ i ∈ Finset.Icc 0 (d - 1), i ∉ ({n / 2 - 1, n / 2} : Finset ℕ) →
            alpha5 C t i = 0 := by
          intro i hi hnot
          have hne1 : i ≠ n / 2 - 1 := by
            intro h
            exact hnot (by simp [h])
          have hne2 : i ≠ n / 2 := by
            intro h
            exact hnot (by simp [h])
          exact class1_alpha5_eq_zero_c3one C t i htypes hcol h3 hpar36 hpar53 htotal ⟨hne1, hne2⟩
        calc
          (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i)
              = ∑ i ∈ ({n / 2 - 1, n / 2} : Finset ℕ), alpha5 C t i :=
                (Finset.sum_subset hsub hvan).symm
          _ = alpha5 C t (n / 2 - 1) + alpha5 C t (n / 2) := by
                have hne : n / 2 - 1 ≠ n / 2 := by omega
                simp [Finset.sum_insert, hne]
      have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) =
          (alpha5 C t (n / 2 - 1) : ℤ) + (alpha5 C t (n / 2) : ℤ) := by exact_mod_cast hsum5
      unfold Psi
      rw [h5z]
      have hle1 : alpha5 C t (n / 2 - 1) ≤
          (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
                Nat.choose (count C 6) w6
            else 0) :=
        le_trans (alpha5_c3one_le_of2 C t htypes hcol h3 hpar36 hpar53 htotal hodd1 hodd5)
          (class1_of2_le_sa5 C)
      have hle2 : alpha5 C t (n / 2) ≤
          (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 + 1 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
                Nat.choose (count C 6) w6
            else 0) :=
        le_trans (alpha5_c3one_le_of4 C t htypes hcol h3 hpar36 hpar53 htotal hodd5)
          (class1_of4_le_sa6 C)
      have hle : (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
                Nat.choose (count C 6) w6
            else 0) +
          (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 + 1 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
                Nat.choose (count C 6) w6
            else 0) ≤
          (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) :=
        class1_alpha3_cum_ge_sa5_add_sa6 C t d htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd5 hdge6
      have hgeZ : (∑ i ∈ Finset.Icc 1 d, (alpha3 C t i : ℤ)) ≥
          (alpha5 C t (n / 2 - 1) : ℤ) + (alpha5 C t (n / 2) : ℤ) := by
        have hsumZ : (alpha5 C t (n / 2 - 1) : ℤ) + (alpha5 C t (n / 2) : ℤ) ≤
            (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
                  Nat.choose (count C 6) w6
              else 0) +
            (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 + 1 then
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
                  Nat.choose (count C 6) w6
              else 0) := by
          exact_mod_cast (Nat.add_le_add hle1 hle2)
        have hleZ : (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
                  Nat.choose (count C 6) w6
              else 0) +
            (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 + 1 then
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
                  Nat.choose (count C 6) w6
              else 0) ≤
            (∑ i ∈ Finset.Icc 1 d, (alpha3 C t i : ℤ)) := by
          exact_mod_cast hle
        omega
      exact sub_nonneg.mpr hgeZ
end N4Code
