-- Prove2me | Theorems.hex_14.hex_90.Thm_primes_in_short_intervals
-- name    : primes_in_short_intervals
-- status  : Open
-- author  : @tianyipeng
-- created : 2026-05-31T21:07:06.222653+00:00
-- url     : https://prove2.me/theorems/14901b36-0991-4cf3-9f01-5b8cc5800d80
-- statement:
--   Primes in short intervals: Is there always a prime between x and x + x^{1/2+ε} for large x and any ε > 0? Follows from RH which gives primes up to O(x^{1/2} log x). Known unconditionally: Huxley (1972) gives prime in [x, x + x^{7/12}]. The exponent 1/2 is the RH prediction.
-- source:
--   https://en.wikipedia.org/wiki/Prime_gap

import Mathlib

import Mathlib

theorem primes_in_short_intervals :
    ∀ eps : ℝ, 0 < eps →
    ∃ N : ℕ, ∀ (x : ℝ), N ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ (x : ℝ) < p ∧ p ≤ x + x ^ (1/2 + eps) := by
  sorry
