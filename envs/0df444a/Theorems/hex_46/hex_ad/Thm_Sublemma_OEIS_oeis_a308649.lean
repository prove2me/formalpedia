-- Prove2me | Theorems.hex_46.hex_ad.Thm_Sublemma_OEIS_oeis_a308649
-- name    : Sublemma.OEIS.oeis_a308649
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:32.078486+00:00
-- url     : https://prove2.me/theorems/46ad181a-5420-594a-8049-4f7db682c381
-- title:
--   A308649: consecutive primes forming a triangle of area 2
-- statement:
--   # A308649: consecutive primes forming a triangle of area 2
--
--   Source: https://oeis.org/A308649
--
--   Name (from the entry): Primes prime(k) such that (prime(k), prime(k+1)), (prime(k+2), prime(k+3)),
--   (prime(k+4), prime(k+5)) form a triangle of area 2.
--
--   Claim (from the comments of the entry): Dickson's conjecture implies that the sequence is
--   infinite.
--
--   Formalization notes.
--   * prime(k) is `Nat.nth Nat.Prime k` (0-indexed here; the shift of index is irrelevant for the set
--     of terms). The area of the triangle with vertices A, B, C is |det(B - A, C - A)| / 2, so the
--     sequence is the set of primes prime(k) for which this area, computed exactly in the rationals,
--     equals 2. The first terms of this set are 59, 739, 1601, 2777, ... as in the entry.
--   * Dickson's conjecture is stated in its standard form for linear forms: if k linear forms
--     c_i m + b_i with integer coefficients and c_i >= 1 have no fixed prime divisor of their
--     product (for every prime p some integer m makes the product not divisible by p), then there
--     are infinitely many natural numbers m for which all c_i m + b_i are positive primes.
--   * The claim is the implication: Dickson's conjecture implies that the set is infinite.
-- source:
--   https://oeis.org/A308649

import Mathlib
import Definitions.hex_d5.hex_d2.Def_Sublemma_Rem_oeis_a308649

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a308649 : Dickson → terms.Infinite := by sorry
end Sublemma.OEIS
