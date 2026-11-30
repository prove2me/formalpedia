-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_succ_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:53:22.926045+00:00
-- url     : https://prove2.me/submissions/06ce122c-039c-4e78-ba2c-97efd02d7e9a

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_01.hex_71.Thm_Scott1980_Neighborhood_split_fst_subset
import Theorems.hex_ba.hex_17.Thm_Scott1980_Neighborhood_split_snd_subset
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ
import Theorems.hex_de.hex_cf.Thm_Scott1980_Neighborhood_atomU_invariant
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
    atomU split X Δ δ (n + 1) ⊆ atomU split X Δ δ n := by
  obtain ⟨hmatch, hmem, -⟩ := atomU_invariant split X Δ hΔ hsplit n
  rw [atomU_succ]
  by_cases hδ : δ n = true
  · simp only [hδ, if_true]; exact split_fst_subset hsplit (hmatch δ) (hmem δ) (X n)
  · simp only [hδ]; exact split_snd_subset hsplit (hmatch δ) (hmem δ) (X n)
end Scott1980.Neighborhood
