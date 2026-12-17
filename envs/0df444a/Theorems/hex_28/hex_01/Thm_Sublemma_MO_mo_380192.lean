-- Prove2me | Theorems.hex_28.hex_01.Thm_Sublemma_MO_mo_380192
-- name    : Sublemma.MO.mo_380192
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:37.706209+00:00
-- url     : https://prove2.me/theorems/2801a41d-c5c7-5ff0-8a67-1f56501c0fc4
-- title:
--   A common denominator for exponential truncations at integers
-- statement:
--   # A common denominator for exponential truncations at integers
--   The question observes that k! is a common denominator of the terms of the
--   exponential Taylor truncation. This proves the observation for every
--   integer input a and every term j ≤ k.
--
--   Source: https://mathoverflow.net/questions/380192
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/380192

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_380192 : ∀ (a : ℤ) (k j : ℕ), j ≤ k → ∃ z : ℤ,
    (k.factorial : ℚ) * ((a : ℚ)^j / (j.factorial : ℚ)) = z := by sorry
end Sublemma.MO
