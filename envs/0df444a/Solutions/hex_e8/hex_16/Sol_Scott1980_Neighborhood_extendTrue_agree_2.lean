-- Prove2me | solution 2 for Scott1980.Neighborhood.extendTrue_agree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:20.010511+00:00
-- url     : https://prove2.me/submissions/1370ff10-3740-486f-8f50-cc592325f3bd

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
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
omit hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution {n : ℕ} (δ' : Fin n → Bool) (i : ℕ) (hi : i < n) :
    extendTrue δ' i = δ' ⟨i, hi⟩ := by simp [extendTrue, hi]
end Scott1980.Neighborhood
