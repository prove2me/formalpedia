-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.apply_eq_zero_of_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:24:28.764799+00:00
-- url     : https://prove2.me/submissions/0f33ce6a-6d84-4321-baa9-1052208bd848

import Mathlib
theorem solution {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X) (hs : ∀ y z, β y z = β z y)
    (hβ : ∀ y, 0 ≤ β y y) {z : X} (hz : β z z = 0) (w : X) : β z w = 0 := by
  have key : ∀ n : ℤ, 0 ≤ β w w + 2 * n * β z w := by
    intro n
    have := hβ (w + n • z)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hz] at this
    rw [hs w z] at this
    nlinarith
  by_contra hne
  have hb : 0 < |β z w| := abs_pos.2 hne
  have := key (-(β w w + 1) * (if 0 < β z w then 1 else -1))
  split_ifs at this with h
  · nlinarith [hβ w]
  · have : β z w < 0 := lt_of_le_of_ne (not_lt.1 h) hne
    nlinarith [hβ w]
