-- Prove2me | solution 1 for Nikodym.LowerBound.lift_downClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:46:56.42728+00:00
-- url     : https://prove2.me/submissions/40404897-11f7-4bab-acf0-727f867a1798

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    ∀ β ∈ lift S, ∀ γ : Fin (d + 1) → ℕ, (∀ i, γ i ≤ β i) → γ ∈ lift S := by
  intro β hβ γ hγ
  exact hS _ hβ _ fun i ↦ hγ (Fin.castSucc i)
end Nikodym.LowerBound
