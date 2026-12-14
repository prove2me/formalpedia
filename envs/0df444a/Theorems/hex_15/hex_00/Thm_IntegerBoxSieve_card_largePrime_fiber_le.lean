-- Prove2me | Theorems.hex_15.hex_00.Thm_IntegerBoxSieve_card_largePrime_fiber_le
-- name    : IntegerBoxSieve.card_largePrime_fiber_le
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:19:03.0802+00:00
-- url     : https://prove2.me/theorems/15006254-2979-5dcc-8e6a-db2d43a3e559
-- title:
--   Large-prime bound for an integer polynomial fiber
-- statement:
--   Let A∈Z[X], E≠0, N>0 and |E|≤(N+1)^k. Suppose the leading coefficient of A is nonzero and has absolute value at most 2N. The number of integers t in [−N,N] for which some prime p>2N divides both E and A(t) is at most k times the natural degree of A.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/LargePrimeFiber.lean#L94-L126

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Theorems.hex_be.hex_c1.Thm_IntegerBoxSieve_card_dvd_eval_le_of_large_prime

set_option autoImplicit false

namespace IntegerBoxSieve

open scoped Classical







/-- A sufficiently large prime divisor of the eliminant at a fixed
base point is one of a bounded number of primes. Each such prime
contributes at most the univariate degree to the fiber. -/
theorem card_largePrime_fiber_le (A : Polynomial ℤ) (E : ℤ) (N k : ℕ)
    (hN : 0 < N) (hE : E ≠ 0) (hgrowth : E.natAbs ≤ (N+1)^k)
    (hcoeff : A.leadingCoeff.natAbs ≤ 2*N) (hA : A.leadingCoeff ≠ 0) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t =>
      ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E ∧ (p : ℤ) ∣ A.eval t).card) ≤
      k * A.natDegree := by sorry



end IntegerBoxSieve
