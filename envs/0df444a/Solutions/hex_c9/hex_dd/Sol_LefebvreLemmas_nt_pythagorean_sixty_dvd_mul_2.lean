-- Prove2me | solution 2 for LefebvreLemmas.nt_pythagorean_sixty_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:16:44.711366+00:00
-- url     : https://prove2.me/submissions/29bd445a-84b9-4210-93bb-19dbdc42fef6

import Mathlib

set_option autoImplicit false

theorem solution (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 60 ∣ a * b * c := by
  have h3 : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x * y * z = 0 := by decide
  have h5 : ∀ x y z : ZMod 5, x ^ 2 + y ^ 2 = z ^ 2 → x * y * z = 0 := by decide
  have h16 : ∀ x y z : ZMod 16, x ^ 2 + y ^ 2 = z ^ 2 → 4 * (x * y * z) = 0 := by decide
  have d3 : (3 : ℤ) ∣ a * b * c := by
    have := h3 a b c (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; exact this)
  have d5 : (5 : ℤ) ∣ a * b * c := by
    have := h5 a b c (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by push_cast; exact this)
  have d4 : (4 : ℤ) ∣ a * b * c := by
    have := h16 a b c (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) h)
    have h' : (16 : ℤ) ∣ 4 * (a * b * c) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (by push_cast; exact this)
    obtain ⟨t, ht⟩ := h'
    exact ⟨t, by linarith⟩
  have d12 : (12 : ℤ) ∣ a * b * c := by
    have := IsCoprime.mul_dvd (by norm_num : IsCoprime (3 : ℤ) 4) d3 d4
    norm_num at this; exact this
  have := IsCoprime.mul_dvd (by norm_num : IsCoprime (12 : ℤ) 5) d12 d5
  norm_num at this; exact this
