-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.BergDual.re_twist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:18.374889+00:00
-- url     : https://prove2.me/submissions/9312237b-9e9d-4c01-9222-53b9d608e6c3

import Mathlib
set_option autoImplicit false

theorem solution (g : ℂ →+* ℂ) (hg : g = RingHom.id ℂ ∨ g = starRingEnd ℂ) {n : ℕ} (b : Fin n → ℂ)
    (M : Fin n → Fin n → ℂ) :
    (∑ j, ∑ j', g (b j) * starRingEnd ℂ (g (b j')) * g (M j j')).re =
      (∑ j, ∑ j', b j * starRingEnd ℂ (b j') * M j j').re := by
  rcases hg with rfl | rfl
  · simp
  · have : (∑ j, ∑ j', starRingEnd ℂ (b j) * starRingEnd ℂ (starRingEnd ℂ (b j')) * starRingEnd ℂ (M j j'))
        = starRingEnd ℂ (∑ j, ∑ j', b j * starRingEnd ℂ (b j') * M j j') := by
      simp [map_sum, map_mul]
    rw [this, Complex.conj_re]
