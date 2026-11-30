-- Prove2me | solution 1 for LefebvreVariations.stable_matching_four_at_least_ten
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:42:02.318957+00:00
-- url     : https://prove2.me/submissions/fd74b307-2072-484a-9989-a00de31f05a3

import Mathlib

/-- the Klein four-group permutations used as rank vectors -/
def P0 : Equiv.Perm (Fin 4) := Equiv.refl _
def P1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def P2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def P3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

theorem solution :
    ∃ mp wp : Fin 4 → Equiv.Perm (Fin 4),
      10 ≤ {σ : Equiv.Perm (Fin 4) | ∀ m w, w ≠ σ m →
        ¬ (mp m w < mp m (σ m) ∧ wp w m < wp w (σ.symm w))}.ncard := by
  refine ⟨![P0, P1, P2, P3], ![P3, P2, P1, P0], ?_⟩
  rw [show {σ : Equiv.Perm (Fin 4) | ∀ m w, w ≠ σ m →
        ¬ (![P0, P1, P2, P3] m w < ![P0, P1, P2, P3] m (σ m) ∧
          ![P3, P2, P1, P0] w m < ![P3, P2, P1, P0] w (σ.symm w))} =
      ↑(Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => ∀ m w, w ≠ σ m →
        ¬ (![P0, P1, P2, P3] m w < ![P0, P1, P2, P3] m (σ m) ∧
          ![P3, P2, P1, P0] w m < ![P3, P2, P1, P0] w (σ.symm w))) by ext; simp,
    Set.ncard_coe_finset]
  decide +kernel
