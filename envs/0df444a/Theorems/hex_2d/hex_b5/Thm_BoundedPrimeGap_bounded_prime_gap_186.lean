-- Prove2me | Theorems.hex_2d.hex_b5.Thm_BoundedPrimeGap_bounded_prime_gap_186
-- name    : BoundedPrimeGap.bounded_prime_gap_186
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T10:55:52.750115+00:00
-- url     : https://prove2.me/theorems/2db53b18-688e-56fa-8b77-6a2b1917540f
-- title:
--   Bounded prime gaps: $H_1 \le 186$
-- statement:
--   There are infinitely many primes $p$ for which some prime $q$ satisfies $p<q\le p+186$. Equivalently, infinitely many consecutive-prime gaps $p_{n+1}-p_n$ are at most 186, that is, $H_1=\liminf_{n\to\infty}(p_{n+1}-p_n)\le 186$. The statement only asks for some prime $q$ in the interval, not that $q$ be the next prime after $p$.
-- source:
--   Template for the bounded-prime-gaps campaign; instance of BoundedPrimeGap.bounded_prime_gap_246_v2 (D.H.J. Polymath, arXiv:1407.4897, Theorem 1.4(i)) with 246 replaced by {{value}}.

import Mathlib

namespace BoundedPrimeGap

theorem bounded_prime_gap_186 :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 186}.Infinite := by
  sorry

end BoundedPrimeGap
