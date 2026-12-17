-- Prove2me | Theorems.hex_03.hex_61.Thm_Sublemma_OEIS_oeis_a228255
-- name    : Sublemma.OEIS.oeis_a228255
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:51.136811+00:00
-- url     : https://prove2.me/theorems/03618408-c69d-5743-8934-937729231d8b
-- title:
--   A228255: Number of third differences of arrays of length n+3 of numbers in 0..3.
-- statement:
--   # A228255: Number of third differences of arrays of length n+3 of numbers in 0..3.
--
--   Source: https://oeis.org/A228255
--   Credit: @ceejcake
--
--   Formalizes Colin Barker's closed-form conjecture (Sep 10 2018) for OEIS A228255 (offset 1):
--   `a(n) = 4^(3 + n) - 3^(3 + n)` for all `n > 5`.
--   (The same comment also conjectures a rational g.f. with denominator `(1 - 3x)(1 - 4x)`; given the
--   listed initial terms, that g.f. is equivalent to this closed form, which is the part stated here.)
--
--   Conventions:
--   * An array of length `n + 3` with entries in `0..3` is modeled as `x : Fin (n + 3) → Fin 4`.
--   * Its third difference array `thirdDiff n x : Fin n → ℤ` has `i`-th entry
--     `(x (i + 3) : ℤ) - 3 * (x (i + 2) : ℤ) + 3 * (x (i + 1) : ℤ) - (x i : ℤ)` (computed in `ℤ`).
--   * `a n` is the number of distinct third difference arrays `(Finset.univ.image (thirdDiff n)).card`.
--   * Initial values match OEIS A228255 DATA:
--     `a(1) = 25`, `a(2) = 319`, `a(3) = 2511`, and `a(6) = 242461 = 4^9 - 3^9`.
-- source:
--   https://oeis.org/A228255

import Mathlib
import Definitions.hex_f1.hex_4b.Def_Sublemma_Rem_oeis_a228255

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a228255 : ∀ n : ℕ, 5 < n → a n = 4 ^ (3 + n) - 3 ^ (3 + n) := by sorry
end Sublemma.OEIS
