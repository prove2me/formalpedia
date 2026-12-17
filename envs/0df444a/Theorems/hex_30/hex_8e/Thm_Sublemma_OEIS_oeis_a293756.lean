-- Prove2me | Theorems.hex_30.hex_8e.Thm_Sublemma_OEIS_oeis_a293756
-- name    : Sublemma.OEIS.oeis_a293756
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:24.499815+00:00
-- url     : https://prove2.me/theorems/308e22c1-1fae-54fc-bdd6-9788a94668e8
-- title:
--   OEIS A293756: under the prime k-tuple conjecture, A293756 is infinite
-- statement:
--   # OEIS A293756: under the prime k-tuple conjecture, A293756 is infinite
--
--   Source: https://oeis.org/A293756
--   Credit: Sudharsan Rajendiran
--
--   A293756(n) is the smallest number `k` with `n` prime factors such that `d + k/d` is prime for every
--   divisor `d` of `k` (1, 2, 6, 30, 210, 186162, ...). Carl Pomerance remarked (Nov 2017) that if the
--   k-tuple conjecture is true, then this sequence is infinite, i.e., `a(n)` exists for every `n`. We state
--   this implication, with the k-tuple conjecture in its standard form for linear forms (Dickson's
--   conjecture): if `k` linear forms `c_i m + b_i` with `c_i ≥ 1` have no fixed prime divisor of their
--   product, then they are simultaneously positive primes for infinitely many `m`.
--
--   Conventions: the number of prime factors is `k.primeFactors.card` (any such `k` is squarefree, since
--   `p^2 ∣ k` makes `p + k/p` divisible by `p` and larger than `p`, so this agrees with counting with
--   multiplicity); `k / d` is exact for `d ∣ k`. The sequence is infinite iff for every `n` some `k` with
--   the property has `n` prime factors.
-- source:
--   https://oeis.org/A293756

import Mathlib
import Definitions.hex_09.hex_de.Def_Sublemma_Rem_oeis_a293756

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a293756 : KTuple → ∀ n : ℕ, ∃ k : ℕ, k.primeFactors.card = n ∧ Good k := by sorry
end Sublemma.OEIS
