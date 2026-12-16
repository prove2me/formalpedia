-- Prove2me | solution 1 for Sublemma.MO.mo_291012
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:54.850352+00:00
-- url     : https://prove2.me/submissions/5f82a0d2-a8a5-452c-9644-3f9705319134

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution :
  let gridSetoid (n m k : ℕ) : Setoid (Fin n → Fin m → Fin k) := {
    r := fun f g => ∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)), ∀ i j, g (σ i) (τ j) = f i j
    iseqv :=
      { refl := fun f => ⟨1, 1, fun _ _ => rfl⟩
        symm := by
          rintro f g ⟨σ, τ, h⟩
          exact ⟨σ⁻¹, τ⁻¹, fun i j => by simpa using (h (σ⁻¹ i) (τ⁻¹ j)).symm⟩
        trans := by
          rintro f g h ⟨σ, τ, h1⟩ ⟨σ', τ', h2⟩
          exact ⟨σ.trans σ', τ.trans τ', fun i j => by simp [h2, h1]⟩ } }
  Nat.card (Quotient (gridSetoid 2 3 2)) = 13 ∧
    ((1 : ℚ) / 12 * 2 ^ 6 + 1 / 4 * 2 ^ 4 + 1 / 3 * 2 ^ 3 + 1 / 6 * 2 ^ 2 + 1 / 6 * 2 = 13) := by
  intro gridSetoid
  refine ⟨?_, by norm_num⟩
  let : DecidableRel (gridSetoid 2 3 2).r := fun f g => by
    unfold gridSetoid
    simp only
    infer_instance
  rw [Nat.card_eq_fintype_card]
  decide +kernel
