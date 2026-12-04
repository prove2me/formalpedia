-- Prove2me | Theorems.hex_2c.hex_50.Thm_LefebvreLemmas_nt_card_divisors_le_two_mul_sqrt
-- name    : LefebvreLemmas.nt_card_divisors_le_two_mul_sqrt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:32.688483+00:00
-- url     : https://prove2.me/theorems/2c50fc18-3f19-5c56-98da-6e2c3c324456
-- title:
--   Card divisors le two mul sqrt
-- statement:
--   For every natural number $n$, the number $\tau(n)$ of positive divisors of $n$ satisfies $\tau(n) \le 2\lfloor\sqrt{n}\rfloor$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Divisor count bound.** For every natural number `n`, the number of divisors satisfies `τ(n) ≤ 2 ⌊√n⌋`. -/
theorem nt_card_divisors_le_two_mul_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  sorry

end LefebvreLemmas
