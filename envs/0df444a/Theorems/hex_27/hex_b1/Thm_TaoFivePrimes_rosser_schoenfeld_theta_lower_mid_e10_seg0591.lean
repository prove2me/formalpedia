-- Prove2me | Theorems.hex_27.hex_b1.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_mid_e10_seg0591
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_e10_seg0591
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-09T14:01:21.620631+00:00
-- url     : https://prove2.me/theorems/27b10d07-d024-4c27-afed-165903ad7da4
-- title:
--   Rosser--Schoenfeld (3.14) finite range $10^9< t\le 10^{10}$: certificate segment 591 of 1348
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural), and suppose the integer $B=5320983839064756638001$ satisfies $B/2^{40}\le\theta(4839487172)$.
--
--   Then for every integer $n$ with $4839487172\le n\le 4846174721$,
--
--   $$
--   (n+1)-10\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the integer $A=5328336293379875203110$ satisfies $A/2^{40}\le\theta(4846174722)$.
--
--   Role: this is segment $591$ of $1348$ consecutive segments covering $10^9<n\le 10^{10}$, the finite verification behind the range $10^9<t\le10^{10}$ of Rosser and Schoenfeld's inequality (3.14), $t\,(1-1/(2\log t))<\theta(t)$ (Theorem 4), which is the parent node `TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid`. Since $\theta$ is constant between consecutive integers, the bound at the integers $n$ with $n\le t<n+1$ gives the bound for real $t$, and $20\sqrt t<t/(2\log t)$ holds for $t\ge10^8$. The hypothesis is the lower bound for $\theta$ handed on by the previous segment (for the first segment it is the second conjunct of `TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_lower_cert151`, the last segment of the range $10^8\le n\le10^9$); the second conjunct is the lower bound this segment hands to the next one. Both conjuncts are unconditional finite statements about the primes up to $4846174722$.
--
--   **Formalization Note** The constant $10$ in front of $\sqrt{n+1}$ is a formalization choice: it is weaker than the $2\sqrt{t}$ of Rosser--Schoenfeld's Theorem 19 (which is stated only up to $10^8$) and is all that (3.14) needs on this range. The segment endpoints and the integers $A$, $B$ are the exact values produced by the certificate chain; segment $k$'s $A$ is segment $k+1$'s $B$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), 64--94, Theorem 4, p. 70, eq. (3.14), https://doi.org/10.1215/ijm/1255631807 (finite verification of the range 10^9 < t <= 10^10, integer certificate segment 591 of 1348; the finite part of the Five Primes node TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid, used in T. Tao, arXiv:1201.6656, Section 9)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes

theorem rosser_schoenfeld_theta_lower_mid_e10_seg0591
    (hbase : (5320983839064756638001 : Real) / 2 ^ 40 <= Chebyshev.theta (4839487172 : Real))
    (n : Nat) (h1 : 4839487172 <= n) (h2 : n <= 4846174721) :
    (((n : Real) + 1) - 10 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((5328336293379875203110 : Real) / 2 ^ 40 <= Chebyshev.theta (4846174722 : Real)) := by sorry

end TaoFivePrimes
