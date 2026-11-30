-- Prove2me | Theorems.hex_25.hex_0e.Thm_GaussProcSparsify_Optimal_Euler_weight_variance_bound
-- name    : GaussProcSparsify.Optimal.Euler.weight_variance_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:44.783227+00:00
-- url     : https://prove2.me/theorems/250ead4e-d833-522e-8124-6482f4e6c8b4
-- title:
--   Brascamp–Lieb for linear functions under log-concave Gaussian tilts
-- statement:
--   This is the linear case of the Brascamp–Lieb variance inequality (Lemma 10, PDF p. 13) for a log-concave perturbation of the standard Gaussian measure, in the form used in Step 4 of the proof of Lemma 11 (PDF p. 16).
--
--   Let $\gamma_n=N(0,I_n)$ and let $w:\mathbb R^n\to[0,1]$ be measurable and midpoint log-concave:
--   $$w(x)\,w(y)\le w\!\Big(\tfrac{x+y}2\Big)^2\qquad\text{for all }x,y\in\mathbb R^n .$$
--   Put $\rho=\mathbb E_{\gamma_n}[w]$ and, for $u\in\mathbb R^n$, $m=\mathbb E_{\gamma_n}[w(g)\,(g\cdot u)]/\rho$ (with $m=0$ if $\rho=0$). Then
--   $$\mathbb E_{g\sim\gamma_n}\Big[w(g)\,\big(g\cdot u-m\big)^2\Big]\;\le\;\rho\,\|u\|_2^2 .$$
--
--   Equivalently, if $\rho>0$ and $\mu$ is the probability measure $d\mu=\rho^{-1}w\,d\gamma_n$ (whose potential $\tfrac12\|x\|^2-\log w$ is $1$-strongly convex), then $\operatorname{Var}_\mu(x\cdot u)\le\|u\|_2^2$. In the proof of Lemma 11, $w$ is a softmax weight $\omega_t$ and this bounds each variance in equation (19).
--
--   **Formalization Note** The quotient is a real division, so the degenerate case $\rho=0$ reads $0\le 0$.
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF p. 13, Lemma 10 (linear case), as applied in Step 4, PDF p. 16

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.weight_variance_bound {n : ℕ} (w : Vec n → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hlc : ∀ x y : Vec n, w x * w y ≤ w ((1 / 2 : ℝ) • (x + y)) ^ 2) (u : Vec n) :
    ∫ g, w g * (inner ℝ g u - (∫ g', w g' * inner ℝ g' u ∂gaussian n) /
        (∫ g', w g' ∂gaussian n)) ^ 2 ∂gaussian n ≤
      (∫ g, w g ∂gaussian n) * ‖u‖ ^ 2 := by sorry
