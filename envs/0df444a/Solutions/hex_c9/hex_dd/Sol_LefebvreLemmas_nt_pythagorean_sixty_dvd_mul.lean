-- Prove2me | solution 1 for LefebvreLemmas.nt_pythagorean_sixty_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:57:01.734498+00:00
-- url     : https://prove2.me/submissions/ceb55ea9-8a79-4d9b-806e-7db23c4569e9

import Mathlib

set_option autoImplicit false
theorem solution (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 60 ∣ a * b * c := by
  have aux (m : ℕ) (ht : ∀ x y z : ZMod m, x^2+y^2=z^2 → x*y*z=0) : (m : ℤ) ∣ a*b*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    apply ht
    simpa using congrArg (fun t : ℤ => (t : ZMod m)) h
  have h3 := aux 3 (by decide)
  have h8 : (8 : ℤ) ∣ 2 * (a*b*c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
    push_cast
    have check8 : ∀ x y z : ZMod 8, x^2+y^2=z^2 → 2*(x*y*z)=0 := by decide
    apply check8
    simpa using congrArg (fun t : ℤ => (t : ZMod 8)) h
  have h4 : (4 : ℤ) ∣ a*b*c := by omega
  have h5 := aux 5 (by decide)
  norm_num only [Nat.cast_ofNat] at h3 h5
  omega
