-- Prove2me | solution 1 for DensityHalesJewett.Canonization.exists_canonical_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:12.322028+00:00
-- url     : https://prove2.me/submissions/e41fd1b7-dd70-416a-9798-ea359ad3a38a

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Theorems.hex_06.hex_03.Thm_DensityHalesJewett_Subspace_wordMap_compose
public import Theorems.hex_ec.hex_2e.Thm_DensityHalesJewett_Canonization_exists_canonical

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Canonization
variable {α : Type*}
open Subspace
namespace DensityHalesJewett.Canonization
theorem _root_.solution (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : (Fin n → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by
  obtain ⟨N, hN⟩ := exists_canonical α C ℓ
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨V, hV⟩ := hN fun w ↦ χ (wordMap (padInitial α hn) w)
  refine ⟨compose (padInitial α hn) V, ?_⟩
  intro x y hxy
  rw [wordMap_compose, wordMap_compose]
  exact hV x y hxy
end DensityHalesJewett.Canonization
