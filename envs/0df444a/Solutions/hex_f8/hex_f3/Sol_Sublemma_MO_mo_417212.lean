-- Prove2me | solution 1 for Sublemma.MO.mo_417212
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:49.823625+00:00
-- url     : https://prove2.me/submissions/e48a9616-2cfe-4458-af09-a1f97946eeb5

import Mathlib

set_option autoImplicit false

theorem solution : ∀ n : ℕ, (∃ a b : ℕ, n = 2*a + 3*b) ↔ n ≠ 1 := by
  intro n
  constructor
  · rintro ⟨a, b, h⟩
    omega
  · intro h
    by_cases he : n % 2 = 0
    · refine ⟨n / 2, 0, ?_⟩
      omega
    · refine ⟨(n - 3) / 2, 1, ?_⟩
      omega
