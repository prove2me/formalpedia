-- Prove2me | Theorems.hex_36.hex_b6.Thm_LefebvreVariations_prime_gap_lt_1551_between_B_and_2pow64
-- name    : LefebvreVariations.prime_gap_lt_1551_between_B_and_2pow64
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T19:22:38.119793+00:00
-- url     : https://prove2.me/theorems/36b65243-4236-48bc-aaac-6cebd862739b
-- title:
--   Maximal prime gaps between the 80th maximal gap and $2^{64}$ are at most $1550$
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes in zero-based indexing, so $p_0=2$, $p_1=3$, and $p_n=\mathrm{Nat.nth}\,\mathrm{Prime}\,n$, and put
--   $$B=18\,361\,375\,334\,787\,046\,697,$$
--   the start of the 80th first-occurrence maximal prime gap. For every $n$ with
--   $$B < p_n < 2^{64} = 18\,446\,744\,073\,709\,551\,616,$$
--   the next prime gap satisfies
--   $$p_{n+1}-p_n < 1551.$$
--   Equivalently, every prime gap in the interval $(B,2^{64})$ is at most $1550$.
--
--   This is the part of the exhaustive maximal-gap computation below $2^{64}$ that lies beyond the finite maximal-gap table ending at $B+1$. The 80th maximal gap $1550$ starts at $B$; the 2018 Prime Gap Search computation found no larger gap below $2^{64}$, so the next maximal gap starts above $2^{64}$ and every gap in this range is at most $1550$.
--
--   **Formalization Note** The hypotheses bound the prime $p_n$, not the index $n$. The subtraction is in $\mathbb{N}$ and is harmless because consecutive primes increase.
-- source:
--   Prime Gap Search (PGS), Mersenne Forum, exhaustive computation of all maximal prime gaps below 2^64 (25 September 2018), https://primegap-list-project.github.io/fully-analyzed/ ; M. Visser, Verifying the Firoozbakht, Nicholson, and Farhadian conjectures up to the 81st maximal prime gap, Mathematics 7 (2019), no. 8, 691, section 4, https://doi.org/10.3390/math7080691 (uses p*_81 > 2^64 and g*_80 = 1550).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem prime_gap_lt_1551_between_B_and_2pow64 (n : Nat)
    (hnB : 18361375334787046697 < Nat.nth Nat.Prime n)
    (hn : Nat.nth Nat.Prime n < 2 ^ 64) :
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 1551 := by
  sorry

end LefebvreVariations
