-- Prove2me | Theorems.hex_46.hex_06.Thm_LefebvreLemmas_nt_odd_card_divisors_iff_isSquare
-- name    : LefebvreLemmas.nt_odd_card_divisors_iff_isSquare
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:49.894489+00:00
-- url     : https://prove2.me/theorems/46062347-e16f-5e83-8b8d-6d1813450c6e
-- title:
--   Odd card divisors iff issquare
-- statement:
--   For every integer $n \ge 1$, the number $\tau(n)$ of positive divisors of $n$ is odd if and only if $n$ is a perfect square.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`τ(n)` is odd exactly for squares.** For `n ≥ 1`, the number of divisors of `n` is odd if and only if `n` is a perfect square (the involution `d ↦ n / d` pairs the divisors below `√n` with those above it). -/
theorem nt_odd_card_divisors_iff_isSquare (n : ℕ) (hn : 0 < n) : Odd n.divisors.card ↔ IsSquare n := by
  sorry

end LefebvreLemmas
