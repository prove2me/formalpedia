-- Prove2me | solution 1 for Scott1980.Neighborhood.split_fst_eq_inter_Yseq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:46.764239+00:00
-- url     : https://prove2.me/submissions/95d3bdc3-ab1f-45d8-9977-bd64b593426f

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_2e.hex_f0.Thm_Scott1980_Neighborhood_genAtom_congr
import Theorems.hex_01.hex_71.Thm_Scott1980_Neighborhood_split_fst_subset
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ
import Theorems.hex_88.hex_33.Thm_Scott1980_Neighborhood_atomU_congr
import Theorems.hex_de.hex_cf.Thm_Scott1980_Neighborhood_atomU_invariant
import Theorems.hex_fe.hex_58.Thm_Scott1980_Neighborhood_atomU_succ_subset
import Theorems.hex_f8.hex_84.Thm_Scott1980_Neighborhood_extendTrue_restrictFin_agree
import Theorems.hex_9a.hex_e1.Thm_Scott1980_Neighborhood_subset_Yseq
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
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
theorem _root_.solution (δ : ℕ → Bool) (n : ℕ) :
    (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).1 =
      atomU split X Δ δ n ∩ Yseq split X Δ n := by
  obtain ⟨hmatch, hmem, hdisj⟩ := atomU_invariant split X Δ hΔ hsplit n
  set A := genAtom X Δ δ n with hAdef
  set B := atomU split X Δ δ n with hBdef
  set I := (split A B (X n)).1 with hIdef
  set δ2 := Function.update δ n true with hδ2def
  set δ3 := extendTrue (restrictFin δ2 n) with hδ3def
  have hagreefull : ∀ i < n + 1, δ3 i = δ2 i := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact extendTrue_restrictFin_agree δ2 n i hi'
    · simp [hδ3def, extendTrue, hδ2def]
  have hI_eq : atomU split X Δ δ2 (n + 1) = I := by
    rw [atomU_succ]
    have hd2n : δ2 n = true := by simp [hδ2def]
    have hA2 : genAtom X Δ δ2 n = A := by
      apply genAtom_congr; intro i hi; simp [hδ2def, Function.update_of_ne (ne_of_lt hi)]
    have hB2 : atomU split X Δ δ2 n = B := by
      apply atomU_congr; intro i hi; simp [hδ2def, Function.update_of_ne (ne_of_lt hi)]
    rw [hd2n, if_pos rfl, hA2, hB2]
  have hδ3_eq : atomU split X Δ δ3 (n + 1) = I := (atomU_congr split X Δ hagreefull).trans hI_eq
  apply Set.Subset.antisymm
  · have hIsubB : I ⊆ B := split_fst_subset hsplit (hmatch δ) (hmem δ) (X n)
    have hIsubY : I ⊆ Yseq split X Δ n := hδ3_eq ▸ subset_Yseq split X Δ (restrictFin δ2 n)
    exact Set.subset_inter hIsubB hIsubY
  · rintro z ⟨hzB, hzY⟩
    obtain ⟨δ', hz'⟩ := Set.mem_iUnion.mp hzY
    by_cases hagree : ∀ i < n, extendTrue δ' i = δ i
    · have hAeq : genAtom X Δ (extendTrue δ') n = A := genAtom_congr X Δ hagree
      have hBeq : atomU split X Δ (extendTrue δ') n = B := atomU_congr split X Δ hagree
      have hlast : extendTrue δ' n = true := by simp [extendTrue]
      have heq : atomU split X Δ (extendTrue δ') (n + 1) = I := by
        rw [atomU_succ, hAeq, hBeq, hlast, if_pos rfl]
      rwa [heq] at hz'
    · push Not at hagree
      obtain ⟨j, hj, hjne⟩ := hagree
      have hzB' : z ∈ atomU split X Δ (extendTrue δ') n :=
        atomU_succ_subset split X Δ hΔ hsplit (extendTrue δ') n hz'
      have hempty := hdisj δ (extendTrue δ') ⟨j, hj, fun h => hjne (h.symm)⟩
      exact absurd (Set.mem_inter hzB hzB') (by rw [hempty]; simp)
end Scott1980.Neighborhood
