-- Prove2me | solution 2 for Nikodym.LowerBound.lift_downClosed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:29:51.36313+00:00
-- url     : https://prove2.me/submissions/27ef3718-4392-46fd-8526-36a19294f54d

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

set_option maxHeartbeats 400000 in
theorem solution (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    ∀ β ∈ lift S, ∀ γ : Fin (d + 1) → ℕ, (∀ i, γ i ≤ β i) → γ ∈ lift S := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [hS, lift]; done)
  | (simp [hS, lift] <;> ring)
  | (unfold hS lift <;> simp)
  | (simp only [hS, lift] <;> rfl)
