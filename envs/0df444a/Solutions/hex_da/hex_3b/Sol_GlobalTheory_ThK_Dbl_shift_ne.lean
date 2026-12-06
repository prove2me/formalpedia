-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.shift_ne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:11:20.41611+00:00
-- url     : https://prove2.me/submissions/001846e8-498b-4236-804a-1ba201e53911

import Mathlib
set_option autoImplicit false

theorem solution {z k : ℤ} (h : 0 < 2 * z + |k|) (j : ℕ) : (z : ℂ) + ((|k| : ℤ) : ℂ) / 2 ≠ -j := by
  intro heq
  have hre := congr_arg Complex.re heq
  simp only [Complex.add_re, Complex.intCast_re, Complex.div_ofNat_re, Complex.neg_re,
    Complex.natCast_re] at hre
  have h1 : (0 : ℝ) < 2 * (z : ℝ) + ((|k| : ℤ) : ℝ) := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith
