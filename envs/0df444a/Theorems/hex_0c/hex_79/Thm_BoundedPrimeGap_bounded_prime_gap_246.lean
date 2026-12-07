-- Prove2me | Theorems.hex_0c.hex_79.Thm_BoundedPrimeGap_bounded_prime_gap_246
-- name    : BoundedPrimeGap.bounded_prime_gap_246
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-07T13:29:22.921684+00:00
-- url     : https://prove2.me/theorems/0c794c8e-309d-5bc6-be52-4f55ad0d5b5d
-- title:
--   Bounded prime gap: $H_1 \le 246$
-- statement:
--   There are infinitely many primes $p$ for which some prime $q$ satisfies $p<q\le p+246$. Equivalently, infinitely many consecutive-prime gaps are at most $246$: if $q$ is a prime in $(p,p+246]$, the next prime after $p$ is at most $q$; conversely, infinitely many such gaps give infinitely many such $p$. The quantifier only asks for some prime $q$ in the interval, not that it be the next prime after $p$. This is the prime-side formulation of $H_1\le 246$, Theorem 1.4(i) of the source paper.\n\n$$\{p\in\mathbb N: p\ \text{prime},\ \exists q\in\mathbb N,\ q\ \text{prime},\ p<q\le p+246\}\ \text{is infinite}.$$
-- source:
--   D.H.J. Polymath 2014, arXiv:1407.4897v4, https://arxiv.org/abs/1407.4897, Theorem 1.4(i) and Section 3

import Mathlib
import Definitions.hex_21.hex_75.Def_BoundedPrimeGap_definitions

namespace BoundedPrimeGap

theorem bounded_prime_gap_246 :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  sorry

end BoundedPrimeGap
