-- Prove2me | solution 1 for Sublemma.MO.mo_336103
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:00.532536+00:00
-- url     : https://prove2.me/submissions/e73b1546-4570-436a-82da-eeba32fb2ae2

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Pointwise

theorem solution :
    IsLeast {t : ℕ | ∀ X : Finset (Equiv.Perm (Fin 3)), t < X.card →
        Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ} 3 := by
  constructor
  · have key : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
      decide +kernel
    intro X hX _
    exact key X hX
  · intro t ht
    by_contra hlt
    have hlt : t < 3 := not_le.mp hlt
    let X : Finset (Equiv.Perm (Fin 3)) :=
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
    have hcard : X.card = 3 := by decide +kernel
    have hcl : Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
      apply Subgroup.closure_mono
      rintro σ ⟨x, y, hxy, rfl⟩
      simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> decide
    have h := ht X (by omega) hcl
    have hne : X * X * X ≠ Finset.univ := by decide +kernel
    exact hne h
