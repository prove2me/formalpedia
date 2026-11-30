-- Prove2me | Theorems.hex_0d.hex_1b.Thm_LefebvreVariations_prime_gap_lt_1551_below_2pow64
-- name    : LefebvreVariations.prime_gap_lt_1551_below_2pow64
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T19:05:42.886232+00:00
-- url     : https://prove2.me/theorems/0d1b7278-97a9-5140-8c48-9a04ce9b5875
-- title:
--   Maximal prime gaps below $2^{64}$ are at most $1550$
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes in zero-based indexing, so $p_0=2$, $p_1=3$, and $p_n=\mathrm{Nat.nth}\,\mathrm{Prime}\,n$. For every $n$ with
--   $$p_n < 2^{64} = 18\,446\,744\,073\,709\,551\,616,$$
--   the next prime gap satisfies
--   $$p_{n+1}-p_n < 1551.$$
--   Equivalently, the largest prime gap below $2^{64}$ is $1550$, the 80th first-occurrence maximal gap, which starts at
--   $$18\,361\,375\,334\,787\,046\,697.$$
--   This is a finite computational input: the Prime Gap Search project exhaustively analysed all maximal prime gaps below $2^{64}$ (September 2018), and no gap exceeding $1550$ occurs there. The statement is the maximal-gap-table form used to verify Andrica's inequality on the range $B < p_n < 2^{64}$, where $B=18\,361\,375\,334\,787\,046\,697$; the next maximal gap starts above $2^{64}$.
--
--   **Formalization Note** The hypothesis bounds the prime $p_n$, not the index $n$. The subtraction is in $\mathbb{N}$ and is harmless because consecutive primes increase.
-- source:
--   Prime Gap Search (PGS), Mersenne Forum, exhaustive computation of all maximal prime gaps below 2^64 (25 September 2018), https://primegap-list-project.github.io/fully-analyzed/ ; M. Visser, Verifying the Firoozbakht, Nicholson, and Farhadian conjectures up to the 81st maximal prime gap, Mathematics 7 (2019), no. 8, 691, section 4, https://doi.org/10.3390/math7080691 (uses p*_81 > 2^64 and g*_80 = 1550).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem prime_gap_lt_1551_below_2pow64 (n : Nat)
    (hn : Nat.nth Nat.Prime n < 2 ^ 64) :
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 1551 := by
  sorry

end LefebvreVariations
