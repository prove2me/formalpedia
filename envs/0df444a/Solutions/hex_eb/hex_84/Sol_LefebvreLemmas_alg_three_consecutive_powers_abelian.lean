-- Prove2me | solution 1 for LefebvreLemmas.alg_three_consecutive_powers_abelian
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:55.271288+00:00
-- url     : https://prove2.me/submissions/16d8bcdd-146b-4ecb-ad9c-04aa48d24045

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (n : ℕ)
    (h0 : ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n)
    (h1 : ∀ a b : G, (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1))
    (h2 : ∀ a b : G, (a * b) ^ (n + 2) = a ^ (n + 2) * b ^ (n + 2)) (a b : G) :
    a * b = b * a := by
  -- from exponents i and i+1: b^i commutes with a
  have step : ∀ i : ℕ, (∀ a b : G, (a * b) ^ i = a ^ i * b ^ i) →
      (∀ a b : G, (a * b) ^ (i + 1) = a ^ (i + 1) * b ^ (i + 1)) →
      ∀ a b : G, a * b ^ i = b ^ i * a := by
    intro i hi hi1 a b
    have e := hi1 a b
    rw [pow_succ, hi, pow_succ' a i, pow_succ b i] at e
    -- e : a^i * b^i * (a * b) = a * a^i * (b^i * b)
    have e2 : a ^ i * (b ^ i * a) * b = a ^ i * (a * b ^ i) * b := by
      simpa only [mul_assoc, pow_succ] using
        (show a ^ i * b ^ i * (a * b) = a ^ i * a * (b ^ i * b) by
          rw [e, (Commute.self_pow a i).eq])
    exact (mul_left_cancel (mul_right_cancel e2)).symm
  have c0 := step n h0 h1 a b
  have c1 := step (n + 1) h1 h2 a b
  -- a b^(n+1) = b^n a b and b^(n+1) a = b^n b a
  rw [pow_succ, ← mul_assoc, c0, mul_assoc, mul_assoc] at c1
  exact mul_left_cancel c1
