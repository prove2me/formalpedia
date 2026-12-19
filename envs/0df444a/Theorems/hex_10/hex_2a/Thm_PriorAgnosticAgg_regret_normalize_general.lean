-- Prove2me | Theorems.hex_10.hex_2a.Thm_PriorAgnosticAgg_regret_normalize_general
-- name    : PriorAgnosticAgg.regret_normalize_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:58:29.488726+00:00
-- url     : https://prove2.me/theorems/102ab7df-04b9-5c64-af2f-63383cb7a8af
-- title:
--   Lemma 3.3 normalization: $L(f\mid\Theta,\pi)=\Delta^2\,\mathbb E_{\pi^\dagger}[(f^\dagger-p_{12})^2]$ for general signals
-- statement:
--   This is the scaling identity at the heart of the proof of Lemma 3.3 (Eqs. (4)–(5) and the display following them), for arbitrary measurable signal spaces.
--
--   Let $(\Theta,\pi)$ be an instance with $\Theta=\{\theta_1<\theta_2\}$ and $\Delta=\theta_2-\theta_1>0$. Let $(\Theta^\dagger,\pi^\dagger)$ be the normalized instance: the same structure with states relabelled $0$ and $1$ (Eq. (4)). Under $\pi^\dagger$ the reports are the posterior probabilities $p_i=\Pr[\theta=\theta_2\mid s_i]$ and the omniscient forecast is $p_{12}=\Pr[\theta=\theta_2\mid s_1,s_2]$. For an aggregation function $f$ define (Eq. (5))
--   $$f^\dagger(p_1,p_2)=\frac{f(\theta_1+\Delta p_1,\ \theta_1+\Delta p_2)-\theta_1}{\Delta}.$$
--   Then for every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$,
--   $$L(f\mid\Theta,\pi)=\Delta^2\cdot\mathbb E_{\pi^\dagger}\Big[\big(f^\dagger(p_1(s_1),p_2(s_2))-p_{12}(s_1,s_2)\big)^2\Big].$$
--
--   The identity reduces any instance on $\{\theta_1,\theta_2\}$ to one on $\{0,1\}$ with the same signal structure, at the price of the rescaled aggregator $f^\dagger$ and the factor $\Delta^2$. Conditional independence and the number of signals are preserved, which is what lets Lemma 3.3 reduce to the known-state analysis of Arieli et al. (2018).
--
--   **Formalization Note** $\pi^\dagger$ is the published definition `normInst I`. The right-hand side is written as an integral against $\pi^\dagger$, whose reports and Bayes forecast are `(normInst I).report₁`, `(normInst I).report₂` and `(normInst I).bayes`. The case $\Delta=0$ is handled separately by `regret_of_equal_states`.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, Eqs. (2)-(5) and the subsequent display L(f|Θ,π) = Δ²·L(f†|{0,1},π†), pp. 10-11

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_2e.hex_9d.Def_PriorAgnosticAgg_normInst

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_normalize_general (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ < I.θ₂) :
    regret f I = (I.θ₂ - I.θ₁) ^ 2 * ∫ p,
      ((f (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₁ p) (I.θ₁ + (I.θ₂ - I.θ₁) * (normInst I).report₂ p)
          - I.θ₁) / (I.θ₂ - I.θ₁) - (normInst I).bayes p) ^ 2 ∂(normInst I).law := by sorry
end PriorAgnosticAgg
