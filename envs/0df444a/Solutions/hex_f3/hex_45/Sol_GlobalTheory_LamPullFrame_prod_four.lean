-- Prove2me | solution 1 for GlobalTheory.LamPullFrame.prod_four
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:43:44.395891+00:00
-- url     : https://prove2.me/submissions/34b15b1c-0bfd-4584-9c1e-cadfe00f3fc7

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped nonZeroDivisors
variable {g : ℕ}

theorem solution {Mo : Type} [CommMonoid Mo] (F : ULift.{0} (Finset (Fin 2)) → Mo) :
    ∏ I, F I = F ⟨∅⟩ * F ⟨{0}⟩ * F ⟨{1}⟩ * F ⟨{0, 1}⟩ := by
  rw [← Equiv.prod_comp Equiv.ulift.symm]
  have : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0,1}} := by decide
  simp only [this]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [mul_assoc]

