-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:45:35.687122+00:00
-- url     : https://prove2.me/submissions/021a5531-37b7-45f0-909c-c0c4ae9f5095

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_0c.hex_c2.Thm_Scott1980_Neighborhood_genAtom_subset
import Theorems.hex_2e.hex_f0.Thm_Scott1980_Neighborhood_genAtom_congr
import Theorems.hex_01.hex_71.Thm_Scott1980_Neighborhood_split_fst_subset
import Theorems.hex_ba.hex_17.Thm_Scott1980_Neighborhood_split_snd_subset
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ
import Theorems.hex_88.hex_33.Thm_Scott1980_Neighborhood_atomU_congr
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.atomU_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution :
    ∀ n, (∀ δ, genAtom X Δ δ n = ∅ ↔ atomU split X Δ δ n = ∅) ∧
      (∀ δ, atomU split X Δ δ n = ∅ ∨ U.mem (atomU split X Δ δ n)) ∧
      (∀ δ δ', (∃ i < n, δ i ≠ δ' i) →
        atomU split X Δ δ n ∩ atomU split X Δ δ' n = ∅) := by
  have hUmasterNe : (U.master : Set ℚ) ≠ ∅ := Set.Nonempty.ne_empty ⟨0, by norm_num [U]⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun δ => ?_, fun δ => Or.inr U.master_mem, fun δ δ' ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
    show Δ = ∅ ↔ (U.master : Set ℚ) = ∅
    exact ⟨fun h => absurd h hΔ.ne_empty, fun h => absurd h hUmasterNe⟩
  | succ n ih =>
    obtain ⟨ihmatch, ihmem, ihdisj⟩ := ih
    refine ⟨fun δ => ?_, fun δ => ?_, fun δ δ' ⟨i, hi, hne⟩ => ?_⟩
    · have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
      rw [atomU_succ]
      by_cases hδ : δ n = true
      · rw [show genAtom X Δ δ (n + 1) = genAtom X Δ δ n ∩ X n from by simp [genAtom, hδ]]
        simp only [hδ, if_true]
        exact hspec.2.2.1
      · rw [Bool.not_eq_true] at hδ
        have hsub := genAtom_subset X Δ δ n
        rw [show genAtom X Δ δ (n + 1) = genAtom X Δ δ n \ X n from by
          have heq : genAtom X Δ δ (n + 1) = genAtom X Δ δ n ∩ (Δ \ X n) := by simp [genAtom, hδ]
          rw [heq]
          ext x; constructor
          · rintro ⟨hx1, -, hx2⟩; exact ⟨hx1, hx2⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hsub hx1, hx2⟩]
        simp only [hδ]
        exact hspec.2.2.2.1
    · have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
      rw [atomU_succ]
      by_cases hδ : δ n = true
      · simp only [hδ, if_true]; exact hspec.1
      · simp only [hδ]; exact hspec.2.1
    · by_cases hagree : ∀ j < n, δ j = δ' j
      · have hδn : δ n ≠ δ' n := by
          intro heq
          exact hne (by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact hagree i hi'
            · exact heq)
        have hA : genAtom X Δ δ n = genAtom X Δ δ' n := genAtom_congr X Δ hagree
        have hB : atomU split X Δ δ n = atomU split X Δ δ' n := atomU_congr split X Δ hagree
        have hspec := hsplit (ihmatch δ) (ihmem δ) (X n)
        rw [atomU_succ, atomU_succ, hA, hB]
        have hIJ := hspec.2.2.2.2.2
        rcases Bool.eq_false_or_eq_true (δ n) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (δ' n) with h2 | h2 <;>
          simp_all [Set.inter_comm]
      · push Not at hagree
        obtain ⟨j, hj, hjne⟩ := hagree
        have hd : atomU split X Δ δ n ∩ atomU split X Δ δ' n = ∅ := ihdisj δ δ' ⟨j, hj, hjne⟩
        have h1 : atomU split X Δ δ (n + 1) ⊆ atomU split X Δ δ n := by
          rw [atomU_succ]
          by_cases hδ : δ n = true
          · simp only [hδ, if_true]; exact split_fst_subset hsplit (ihmatch δ) (ihmem δ) (X n)
          · simp only [hδ]; exact split_snd_subset hsplit (ihmatch δ) (ihmem δ) (X n)
        have h2 : atomU split X Δ δ' (n + 1) ⊆ atomU split X Δ δ' n := by
          rw [atomU_succ]
          by_cases hδ' : δ' n = true
          · simp only [hδ', if_true]; exact split_fst_subset hsplit (ihmatch δ') (ihmem δ') (X n)
          · simp only [hδ']; exact split_snd_subset hsplit (ihmatch δ') (ihmem δ') (X n)
        exact Set.subset_eq_empty (Set.inter_subset_inter h1 h2) hd
end Scott1980.Neighborhood
