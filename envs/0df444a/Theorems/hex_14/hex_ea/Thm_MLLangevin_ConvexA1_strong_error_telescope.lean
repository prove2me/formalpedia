-- Prove2me | Theorems.hex_14.hex_ea.Thm_MLLangevin_ConvexA1_strong_error_telescope
-- name    : MLLangevin.ConvexA1.strong_error_telescope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:49:44.135966+00:00
-- url     : https://prove2.me/theorems/14ea7601-df4a-5f10-9ea4-096e51df60ec
-- title:
--   Strong error by dyadic telescoping: $\|X_{nh}-\bar X^h_{nh}\|_2\le\sum_k\|\bar X^{h2^{-k}}_{nh}-\bar X^{h2^{-k-1}}_{nh}\|_2$
-- statement:
--   Strong error of the Euler scheme by dyadic telescoping.
--
--   Let $W$ be a standard $d$-dimensional Brownian motion, $b:\mathbb R^d\to\mathbb R^d$ an $L$-Lipschitz drift, $\sigma\in\mathbb R$, and let $X^x$ be a pathwise solution, with continuous paths, of $X^x_t=x+\int_0^tb(X^x_s)\,ds+\sigma W_t$. Write $\bar X^{\eta,x}$ for the Euler scheme with step $\eta$ driven by $W$. Then for every $h>0$ and $n\ge0$,
--   $$\big\|X^x_{nh}-\bar X^{h,x}_{nh}\big\|_2\le\sum_{k=0}^\infty\big\|\bar X^{h2^{-k},x}_{nh}-\bar X^{h2^{-k-1},x}_{nh}\big\|_2 .$$
--
--   Any $L^2$-confluence bound of the form (H₂), $\|\bar X^{\eta}_{m\eta}-\bar X^{\eta/2}_{m\eta}\|_2\le c\,\eta^{\mathfrak a/2}$, therefore yields a uniform-in-time strong error $\|X_{nh}-\bar X^h_{nh}\|_2\le c\,h^{\mathfrak a/2}/(1-2^{-\mathfrak a/2})$ without any Itô calculus. This is the remark of p. 6 of the source that (H₂) is usually obtained by comparing both schemes with the diffusion, used in the reverse direction.
--
--   **Formalization Note** The right-hand side is a sum in $[0,\infty]$. The proof uses the pathwise convergence of the Euler schemes with steps $h2^{-k}$ to $X_{nh}$ (on $\{W_0=0\}$) and Fatou's lemma in $L^2$.
-- source:
--   Egéa–Panloup, arXiv:2109.07753v2, discussion of (H₂), p. 7, and Proposition 5.1, pp. 32–33

import Mathlib
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1

theorem strong_error_telescope {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ∑' k : ℕ, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P := by sorry

end MLLangevin.ConvexA1
