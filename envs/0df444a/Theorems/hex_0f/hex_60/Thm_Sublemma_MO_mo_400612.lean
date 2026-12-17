-- Prove2me | Theorems.hex_0f.hex_60.Thm_Sublemma_MO_mo_400612
-- name    : Sublemma.MO.mo_400612
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:46.172478+00:00
-- url     : https://prove2.me/theorems/0f604a03-5c99-5b4a-938e-ea9ecc78c1ff
-- title:
--   How large must m be compared to n if 2^n - 1 divides 3^m - 1?
-- statement:
--   # How large must m be compared to n if 2^n - 1 divides 3^m - 1?
--   The question asks how much better than the bound m > C n (Bugeaud-Corvaja-Zannier)
--   one can do for natural numbers with 2^n - 1 dividing 3^m - 1. This formalizes only
--   a finite special case of the weakest form of that growth statement: for every n
--   with 2 <= n <= 25 and every m >= 1 with 2^n - 1 dividing 3^m - 1 we have m > n
--   (the constant C = 1, checked for the range n <= 25).
--
--   Source: https://mathoverflow.net/questions/400612
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/400612

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_400612 : ∀ n m : ℕ, 2 ≤ n → n ≤ 25 → 1 ≤ m → (2 ^ n - 1) ∣ (3 ^ m - 1) → n < m := by sorry
end Sublemma.MO
