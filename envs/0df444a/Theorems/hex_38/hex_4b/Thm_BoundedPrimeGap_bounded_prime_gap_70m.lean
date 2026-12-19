-- Prove2me | Theorems.hex_38.hex_4b.Thm_BoundedPrimeGap_bounded_prime_gap_70m
-- name    : BoundedPrimeGap.bounded_prime_gap_70m
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T06:42:58.579702+00:00
-- url     : https://prove2.me/theorems/384b0d1a-7b66-59b6-b69b-74e5e1c40e86
-- title:
--   Bounded prime gaps: $H_1 \le 70000000$ (Zhang)
-- statement:
--   There are infinitely many primes $p$ for which some prime $q$ satisfies $p<q\le p+70{,}000{,}000$. Equivalently, infinitely many consecutive-prime gaps are at most $70{,}000{,}000$: if $q$ is a prime in $(p,p+70{,}000{,}000]$, the next prime after $p$ is at most $q$; conversely, infinitely many such gaps give infinitely many such $p$. The quantifier only asks for some prime $q$ in the interval, not that it be the next prime after $p$. This is Zhang's unconditional bound $H_1\le 70{,}000{,}000$ (Theorem 1 of the source paper).\n\n$$\{p\in\mathbb N: p\ \text{prime},\ \exists q\in\mathbb N,\ q\ \text{prime},\ p<q\le p+70{,}000{,}000\}\ \text{is infinite}.$$
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, Theorem 1 and eq. (1.5)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
open Filter BoundedPrimeGap

namespace BoundedPrimeGap

theorem bounded_prime_gap_70m :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 70000000}.Infinite := by
  sorry

end BoundedPrimeGap
