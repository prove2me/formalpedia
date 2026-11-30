-- Prove2me | Theorems.hex_2a.hex_0e.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_finite_large_high_cert415
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large_high_cert415
-- status  : Proved
-- author  : @lt9
-- created : 2026-09-27T19:01:39.240987+00:00
-- url     : https://prove2.me/theorems/2a0eb771-ddfd-4d10-ac3d-f98ab6ecf04b
-- title:
--   Rosser--Schoenfeld theta lower bound: high range, sieve shard 415
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural) and suppose the integer $B$ below satisfies $B/2^{40}\le\theta(68233037)$.
--
--   Then for every integer $n$ with $68233037\le n\le70820469$,
--
--   $$
--   (n+1)-2\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the accumulated lower bound $A_{415}$ computed by the certificate satisfies $A_{415}/2^{40}\le\theta(70820470)$.
--
--   This is a sub-shard of the finite endpoint certificate of the high sub-range $10^6\le t\le10^8$ in Rosser and Schoenfeld's Theorem 19: the finite verification at the integer endpoints on which $\theta$ is constant. The certificate computes, for a chain of windows, the exact number of primes and the sum of their offsets above each window start (a bit-parallel sieve over the 1229 primes below $10^4$), converts $\log$ at the window start into a fixed-point lower bound, and checks at every checkpoint the exact integer inequality equivalent to $(x+1)-2\sqrt{x+1}\le\theta(x)$. The hypothesis is the quantitative carry handed on by the previous shard, so this shard starts from a tight lower bound for $\theta$; the second conjunct is the carry it hands to the next one.
--
--   **Formalization Note** The split is a Lean file with the whole sieve infrastructure inlined; the shards are independent (the previous carry enters as a hypothesis) and the leaf theorem chains them.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), Theorem 19, p. 82, eq. (4.6), https://doi.org/10.1215/ijm/1255631807 (finite integer endpoint certificate, high sub-range 10^6 <= n <= 10^8, sieve shard 415 of the refined split)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes
theorem rosser_schoenfeld_theta_lower_finite_large_high_cert415
    (hbase : (75015380364331428772 : Real) / 2 ^ 40 <= Chebyshev.theta (68233037 : Real))
    (n : Nat) (h1 : 68233037 <= n) (h2 : n <= 70820469) :
    (((n : Real) + 1) - 2 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((77858421726739856981 : Real) / 2 ^ 40 <= Chebyshev.theta (70820470 : Real)) := by sorry
end TaoFivePrimes
