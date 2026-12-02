-- Prove2me | Theorems.hex_38.hex_74.Thm_SmoothAmbEq_Gaussian_brownian_exp_moment
-- name    : SmoothAmbEq.Gaussian.brownian_exp_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:07:57.87615+00:00
-- url     : https://prove2.me/theorems/3874c497-3767-55fb-ac69-b31bb2e877e1
-- title:
--   Brownian exponential moment: E exp{c∫(W_u − W_t)² du} ≤ 1/(1 − 2c(s−t)²)
-- statement:
--   Let $W$ be a standard Brownian motion on $(\Omega,\mathcal F,P)$. Let $t\ge0$, $h=s-t\ge0$ and $c\ge0$ with $2ch^2<1$. Then
--   $$\mathbf E\Big[\exp\Big\{c\int_t^{s}(W_u-W_t)^2\,du\Big\}\Big]\le\frac{1}{1-2c\,(s-t)^2}.$$
--
--   This is the Brownian estimate in the proof of Lemma C.1. There it is applied with $c=3\sigma_0^4C\sigma^{-2}$, which gives
--   $$\mathbf E\Big[\exp\Big\{3\sigma_0^4C\sigma^{-2}\int_t^s(W_u-W_t)^2\,du\Big\}\Big]\le\frac1{1-6\sigma_0^4C\sigma^{-2}(s-t)^2}\qquad\text{whenever }6\sigma_0^4C\sigma^{-2}(s-t)^2<1 .$$
--   Together with the pathwise bound (C.2) on $(\beta^z_u)^2$, it yields the exponential-moment estimate (C.3) for $\int(\beta^z_u)^2\,du$ over short time intervals.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral of $\exp\{\cdots\}$, so the bound also asserts finiteness. The time integral is written as $\int_0^h(W_{t+u}-W_t)^2\,du$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), proof of Lemma C.1, the display E[exp{3σ₀⁴Cσ⁻²∫_t^s(W_u−W_t)²du}] ≤ 1/(1−6σ₀⁴Cσ⁻²(s−t)²) obtained 'by Taylor's expansion and Jensen's inequality'

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Proof of Lemma C.1 (Appendix C), the Brownian exponential-moment bound behind (C.3): for a
Brownian motion `W`, `t₀ ≥ 0`, `h = s - t₀ ≥ 0` and `c ≥ 0` with `2ch² < 1`,
`E[exp{c ∫_{t₀}^{t₀+h} (W_u - W_{t₀})² du}] ≤ 1/(1 - 2ch²)`
(in the paper `c = 3σ₀⁴Cσ⁻²`, so `2c = 6σ₀⁴Cσ⁻²`). -/
theorem brownian_exp_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t₀ : ℝ≥0) (c h : ℝ)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hsmall : 2 * c * h ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, (W (t₀ + u.toNNReal) ω - W t₀ ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 / (1 - 2 * c * h ^ 2)) := by
  sorry

end SmoothAmbEq.Gaussian
