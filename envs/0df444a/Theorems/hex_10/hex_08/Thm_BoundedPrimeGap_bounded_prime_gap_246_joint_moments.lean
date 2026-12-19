-- Prove2me | Theorems.hex_10.hex_08.Thm_BoundedPrimeGap_bounded_prime_gap_246_joint_moments
-- name    : BoundedPrimeGap.bounded_prime_gap_246_joint_moments
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T21:13:22.963588+00:00
-- url     : https://prove2.me/theorems/1008ecd3-7a50-5df2-809f-cf46353061ed
-- title:
--   Infinitely many prime gaps of at most 246 via simultaneous sieve moments
-- statement:
--   There are infinitely many primes $p$ for which a prime $q$ satisfies $p<q\le p+246$. Equivalently, infinitely many consecutive prime gaps are at most 246.
-- source:
--   D. H. J. Polymath, Variants of the Selberg sieve, and bounded intervals containing many primes, Theorem 1.4(i), https://arxiv.org/abs/1407.4897. The bound is 246.

import Mathlib

namespace BoundedPrimeGap

theorem bounded_prime_gap_246_joint_moments :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  sorry

end BoundedPrimeGap
