-- Prove2me | Theorems.hex_03.hex_60.Thm_FourBlockIP_Cor8_log_bound
-- name    : FourBlockIP.Cor8.log_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:29:59.367053+00:00
-- url     : https://prove2.me/theorems/0360b9ad-2adc-5f31-8697-a2293dd031e2
-- title:
--   Logarithm of the proximity box width is polynomial in the number of variables times $\log\Delta$ (Koutecký–Lassota–Ligthart, proof of Corollary 8)
-- statement:
--   Let $N\ge1$ be the number of variables ($N=p+tn$ for a 4-block integer program) and let $\Delta\ge2$ bound the absolute values of the constraint coefficients. Let
--
--   $$B=N\,(\sqrt N\,\Delta)^N$$
--
--   be the proximity bound from the proof of Corollary 8 (the number of variables times the Hadamard bound on the subdeterminants). Then
--
--   $$1+2B\le\Delta^{5N^2},\qquad\text{hence}\qquad\log_2(1+2B)\le5N^2\log_2\Delta .$$
--
--   After tightening every variable to an interval of length at most $2B$ around an optimal LP solution, the logarithm of the new box width $\|u'-l'\|_\infty\le 2B$ is therefore $N^{O(1)}\cdot\log\Delta$. Substituted into the running time of Theorem 2, this turns the dependence on $\log\|u-l\|_\infty$ into a polynomial factor in $p+tn$, which yields the strongly FPT running time of Corollary 8 for linear objectives.
--
--   **Formalization Note** The exponent $5N^2$ is one explicit choice for the $(p+tn)^{O(1)}$ of the source. The case $\Delta\le1$ is covered by applying the statement with $\max(\Delta,2)$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 15, proof of Corollary 8: 'The Hadamard bound shows that B ≤ (p+tn)·(√(p+tn)·Δ)^{p+tn}. ... log‖u′ − l′‖∞ ≤ log(1+2B) = (p+tn)^{O(1)}·log Δ.'

import Mathlib

namespace FourBlockIP.Cor8

theorem log_bound (N Δ : ℕ) (hN : 1 ≤ N) (hΔ : 2 ≤ Δ) :
    (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ (5 * N ^ 2) ∧
    Real.logb 2 ((1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N)) ≤
      (5 * N ^ 2 : ℕ) * Real.logb 2 Δ := by sorry

end FourBlockIP.Cor8
