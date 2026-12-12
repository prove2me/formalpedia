-- Prove2me | solution 2 for LefebvreLemmas.nt_gcd_factorial_add_one_succ
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T00:55:28.895751+00:00
-- url     : https://prove2.me/submissions/1085d888-c1b9-4fda-b2b7-b7407a35f4f9

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) : Nat.gcd (n.factorial + 1) ((n + 1).factorial + 1) = 1 := by
  set g := Nat.gcd (n.factorial + 1) ((n + 1).factorial + 1)
  have h1 : g ∣ n.factorial + 1 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ (n + 1).factorial + 1 := Nat.gcd_dvd_right _ _
  have h3 : g ∣ (n + 1) * (n.factorial + 1) := dvd_mul_of_dvd_right h1 _
  have e : (n + 1) * (n.factorial + 1) = ((n + 1).factorial + 1) + n := by
    rw [Nat.factorial_succ]; ring
  rw [e] at h3
  have hgn : g ∣ n := (Nat.dvd_add_right h2).1 h3
  have hgf : g ∣ n.factorial := hgn.trans (Nat.dvd_factorial hn le_rfl)
  exact Nat.dvd_one.1 ((Nat.dvd_add_right hgf).1 h1)
