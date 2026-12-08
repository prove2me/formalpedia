-- Prove2me | solution 1 for GlobalTheory.ShFam.OrbitLimit.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:46:20.334149+00:00
-- url     : https://prove2.me/submissions/a1160ea6-ab76-4e0b-bad8-d5729de9c903

import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

theorem solution {N p : ℕ} (hp : p ≤ N) {R : Type} [AddCommMonoid R]
    (f : Fin N → R) :
    ∑ j, f (Fin.castLE hp j) = ∑ a : Fin N, if (a : ℕ) < p then f a else 0 := by
  refine Fintype.sum_of_injective (Fin.castLE hp) (Fin.castLE_injective hp) _ _ ?_ ?_
  · intro a ha
    have h : ¬ (a : ℕ) < p := by
      intro h
      exact ha ⟨⟨a, h⟩, rfl⟩
    simp [h]
  · intro j
    simp [j.isLt]

