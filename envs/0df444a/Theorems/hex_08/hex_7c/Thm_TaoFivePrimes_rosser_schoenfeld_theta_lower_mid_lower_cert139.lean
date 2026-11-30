-- Prove2me | Theorems.hex_08.hex_7c.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_mid_lower_cert139
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_lower_cert139
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-08T11:40:04.889995+00:00
-- url     : https://prove2.me/theorems/087c7c21-9889-47fe-a9e0-822bc06c1398
-- title:
--   Rosser--Schoenfeld (3.14) finite range $10^8\le t\le 10^9$: certificate segment 139 of 151
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural), and suppose the integer $B=1011203688383024899854$ satisfies $B/2^{40}\le\theta(919722338)$.
--
--   Then for every integer $n$ with $919722338\le n\le 925885823$,
--
--   $$
--   (n+1)-10\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the integer $A=1017980689931330188935$ satisfies $A/2^{40}\le\theta(925885824)$.
--
--   Role: this is segment $139$ of $151$ consecutive segments covering $10^8\le n\le 10^9$, the finite verification behind the range $10^8<t\le10^9$ of Rosser and Schoenfeld's inequality (3.14), $t\,(1-1/(2\log t))<\theta(t)$ (Theorem 4), which is the parent node `TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid_lower`. Since $\theta$ is constant between consecutive integers, the bound at the integers $n$ with $n\le t<n+1$ gives the bound for real $t$, and $20\sqrt t<t/(2\log t)$ holds for $t\ge10^8$. The hypothesis is the lower bound for $\theta$ handed on by the previous segment (for the first segment it follows from `TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large` at $t=10^8$); the second conjunct is the lower bound this segment hands to the next one. Both conjuncts are unconditional finite statements about the primes up to $925885824$.
--
--   **Formalization Note** The constant $10$ in front of $\sqrt{n+1}$ is a formalization choice: it is weaker than the $2\sqrt{t}$ of Rosser--Schoenfeld's Theorem 19 (which is stated only up to $10^8$) and is all that (3.14) needs on this range. The segment endpoints and the integers $A$, $B$ are the exact values produced by the certificate chain; segment $k$'s $A$ is segment $k+1$'s $B$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), 64--94, Theorem 4, p. 70, eq. (3.14), https://doi.org/10.1215/ijm/1255631807 (finite verification of the range 10^8 <= t <= 10^9, integer certificate segment 139 of 151; the finite part of the Five Primes node TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid_lower, used in T. Tao, arXiv:1201.6656, Section 9)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes

theorem rosser_schoenfeld_theta_lower_mid_lower_cert139
    (hbase : (1011203688383024899854 : Real) / 2 ^ 40 <= Chebyshev.theta (919722338 : Real))
    (n : Nat) (h1 : 919722338 <= n) (h2 : n <= 925885823) :
    (((n : Real) + 1) - 10 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((1017980689931330188935 : Real) / 2 ^ 40 <= Chebyshev.theta (925885824 : Real)) := by sorry

end TaoFivePrimes
