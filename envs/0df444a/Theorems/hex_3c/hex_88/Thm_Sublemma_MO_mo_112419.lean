-- Prove2me | Theorems.hex_3c.hex_88.Thm_Sublemma_MO_mo_112419
-- name    : Sublemma.MO.mo_112419
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:17.992489+00:00
-- url     : https://prove2.me/theorems/3c88c942-a4f9-5272-ba2c-56b6afb8590a
-- title:
--   A Lambert series identity for Euler's totient function
-- statement:
--   # A Lambert series identity for Euler's totient function
--   The question recalls the classical identity (Hardy and Wright, Theorem 309)
--   sum_{n >= 1} phi(n) x^n / (1 - x^n) = x / (1 - x)^2 for |x| < 1, with phi Euler's
--   totient function, and its consequence sum_{n >= 1} phi(n) / (2^n - 1) = 2 at x = 1/2.
--   The question itself asks for the value of the related sum with (2^n - 1)^2, which is
--   not formalized. This statement formalizes the recalled classical identity for real x with
--   |x| < 1, together with its x = 1/2 consequence.
--
--   Source: https://mathoverflow.net/questions/112419
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/112419

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_112419 :
    (∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2) ∧
    ∑' n : ℕ+, (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) = 2 := by sorry
end Sublemma.MO
