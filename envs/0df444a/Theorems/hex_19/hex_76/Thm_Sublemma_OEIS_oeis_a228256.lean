-- Prove2me | Theorems.hex_19.hex_76.Thm_Sublemma_OEIS_oeis_a228256
-- name    : Sublemma.OEIS.oeis_a228256
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:57.616587+00:00
-- url     : https://prove2.me/theorems/1976e865-b3a6-5fe6-ae70-4737d52c0e5d
-- title:
--   A228256: Number of third differences of arrays of length n+3 of numbers in 0..4.
-- statement:
--   # A228256: Number of third differences of arrays of length n+3 of numbers in 0..4.
--
--   Source: https://oeis.org/A228256
--   Credit: @ceejcake
--
--   Formalizes Colin Barker's closed-form conjecture (Sep 10 2018) for OEIS A228256 (offset 1):
--   `a(n) = 5^(3 + n) - 4^(3 + n)` for all `n > 6`.
--   (The same comment also conjectures a rational g.f. with denominator `(1 - 4x)(1 - 5x)`; given the
--   listed initial terms, that g.f. is equivalent to this closed form, which is the part stated here.)
--
--   Conventions:
--   * An array of length `n + 3` with entries in `0..4` is modeled as `x : Fin (n + 3) → Fin 5`.
--   * Its third difference array `thirdDiff n x : Fin n → ℤ` has `i`-th entry
--     `(x (i + 3) : ℤ) - 3 * (x (i + 2) : ℤ) + 3 * (x (i + 1) : ℤ) - (x i : ℤ)` (computed in `ℤ`).
--   * `a n` is the number of distinct third difference arrays `(Finset.univ.image (thirdDiff n)).card`.
--   * Initial values match OEIS A228256 DATA:
--     `a(1) = 33`, `a(2) = 565`, `a(3) = 6419`, and `a(7) = 8717049 = 5^10 - 4^10`.
-- source:
--   https://oeis.org/A228256

import Mathlib
import Definitions.hex_a2.hex_04.Def_Sublemma_Rem_oeis_a228256

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a228256 : ∀ n : ℕ, 6 < n → a n = 5 ^ (3 + n) - 4 ^ (3 + n) := by sorry
end Sublemma.OEIS
