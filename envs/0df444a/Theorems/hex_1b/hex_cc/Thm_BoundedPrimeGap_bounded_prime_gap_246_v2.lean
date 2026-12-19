-- Prove2me | Theorems.hex_1b.hex_cc.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
-- name    : BoundedPrimeGap.bounded_prime_gap_246_v2
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-08T06:20:21.669248+00:00
-- url     : https://prove2.me/theorems/1bcc1874-b732-5605-9a5c-880ec557a94a
-- title:
--   Bounded prime gap: $H_1 \le 246$
-- statement:
--   There are infinitely many primes $p$ for which some prime $q$ satisfies $p<q\le p+246$. Equivalently, infinitely many consecutive-prime gaps are at most $246$: if $q$ is a prime in $(p,p+246]$, the next prime after $p$ is at most $q$; conversely, infinitely many such gaps give infinitely many such $p$. The quantifier only asks for some prime $q$ in the interval, not that it be the next prime after $p$. This is the prime-side formulation of $H_1\le 246$, Theorem 1.4(i) of the source paper.\n\n$$\{p\in\mathbb N: p\ \text{prime},\ \exists q\in\mathbb N,\ q\ \text{prime},\ p<q\le p+246\}\ \text{is infinite}.$$
-- source:
--   D.H.J. Polymath 2014, arXiv:1407.4897v4, https://arxiv.org/abs/1407.4897, Theorem 1.4(i) and Section 3

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

namespace BoundedPrimeGap

theorem bounded_prime_gap_246_v2 :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  sorry

end BoundedPrimeGap
