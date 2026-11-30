-- Prove2me | Theorems.hex_0e.hex_a0.Thm_LCAntiConc_laplace_weighted_derivative_log
-- name    : LCAntiConc.laplace_weighted_derivative_log
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T10:24:22.212338+00:00
-- url     : https://prove2.me/theorems/0ea06741-ae7c-5b46-a9f6-77206f2926a8
-- title:
--   Degree-logarithmic weighted derivative bound for the Laplace weight
-- statement:
--   For the unit Laplace weight $w(t)=\exp(-|t|)$ there is an absolute constant $D\ge 1$ with the following property. If $N\ge 2$, $R$ is a real polynomial of degree at most $2N$, and $|R(x)|w(x)\le M$ at every real $x$, then $|R'(t)|w(t)\le D\log(N+2)M$ at every real $t$. This is the weighted derivative step for the Laplace majorant in Lemma 4.11.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission, Appendix C.1, Eq. (C.3), manuscript p.47 (PDF p.49), with its application on p.48 (PDF p.50), unit Laplace case a=1; https://prove2.me/theorems/39e58224-b9c6-42b9-bb52-0d4c502a40be. Weighted Markov–Bernstein inequality: Paul Nevai and Vilmos Totik, Weighted polynomial inequalities, Constructive Approximation 2 (1986), 113–127, https://doi.org/10.1007/BF01893420.

import Mathlib

namespace LCAntiConc

theorem laplace_weighted_derivative_log :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ 2 * N →
      ∀ M : ℝ, (∀ x : ℝ, |R.eval x| * Real.exp (-|x|) ≤ M) →
      ∀ t : ℝ, |R.derivative.eval t| * Real.exp (-|t|) ≤
        D * Real.log ((N : ℝ) + 2) * M := by sorry

end LCAntiConc
