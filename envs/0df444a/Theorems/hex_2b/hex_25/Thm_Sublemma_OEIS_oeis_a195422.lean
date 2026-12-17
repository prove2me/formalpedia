-- Prove2me | Theorems.hex_2b.hex_25.Thm_Sublemma_OEIS_oeis_a195422
-- name    : Sublemma.OEIS.oeis_a195422
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:18.298968+00:00
-- url     : https://prove2.me/theorems/2b25e1e4-6b0d-5f81-9aae-bae7e0b4cd42
-- title:
--   Two recurrences for OEIS A195422
-- statement:
--   # Two recurrences for OEIS A195422
--
--   Source: https://oeis.org/A195422
--   Credit: @hermitokatt
--
--   The sequence (offset 1): permanents of certain n X 2 cyclic (1,-1) matrices, given in the entry by
--   `a(n) = Sum_{k=0..n} (-2)^k * 2n * binomial(2n-k, k) * (n-k)! / (2n-k)`, used as the definition.
--   Data: -3, 2, 2, -8, 16, -16, 80, 384, ….
--
--   The entry records two conjectures (R. J. Mathar, Jul 20 2016):
--   1. `(-n+2) a(n) + (n^2-4n+6) a(n-1) + 2(n^2-2n+3) a(n-2) + 8(n-1) a(n-3) = 0`;
--   2. `a(n) - n a(n-1) - 8 a(n-2) + 4(n-4) a(n-3) + 16 a(n-4) = 0`.
--   `main` states both.
--
--   Reading.
--   * The offset is 1. Each recurrence is stated for every `n` for which all its terms are defined:
--     `n ≥ 4` for the first, `n ≥ 5` for the second (both checked numerically up to `n = 39`).
--   * For `n ≥ 1` and `k ≤ n`, `2n - k ≥ n ≥ 1`, so the division and the natural-number subtractions
--     are exact. (`a 0` is never used.)
--   * The summand has a division, so terms and coefficients are in `ℚ`.
-- source:
--   https://oeis.org/A195422

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Sublemma_Rem_oeis_a195422

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a195422 :
    (∀ n : ℕ, 4 ≤ n →
      (-(n : ℚ) + 2) * a n + ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) * a (n - 1) +
        2 * ((n : ℚ) ^ 2 - 2 * (n : ℚ) + 3) * a (n - 2) + 8 * ((n : ℚ) - 1) * a (n - 3) = 0) ∧
    (∀ n : ℕ, 5 ≤ n →
      a n - (n : ℚ) * a (n - 1) - 8 * a (n - 2) + 4 * ((n : ℚ) - 4) * a (n - 3) + 16 * a (n - 4) = 0) := by sorry
end Sublemma.OEIS
