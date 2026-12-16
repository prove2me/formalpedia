-- Prove2me | solution 1 for Sublemma.MO.mo_76941
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:48.341503+00:00
-- url     : https://prove2.me/submissions/39585f69-9022-4c8f-a2ad-6eaedfed493f

import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution : ∀ n : ℕ, 0 < n →
  ((∀ i : ℕ, i < n → i % 2 ≠ ((i+1) % n) % 2) ↔ n % 2 = 0) := by
  intro n hn
  constructor
  · intro h
    by_contra hodd
    have h1 := h (n - 1) (by omega)
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self] at h1
    omega
  · intro he i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : i + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
