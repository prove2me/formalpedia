-- Prove2me | Theorems.hex_23.hex_ea.Thm_ReputationExit_cutoff_survival_threshold
-- name    : ReputationExit.cutoff_survival_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:45:31.736314+00:00
-- url     : https://prove2.me/theorems/23ea4317-b564-50d7-afe8-6c218b438ac5
-- title:
--   Survival under cutoff play: $f = 1-P_\theta(\theta^*)$ and the Chebyshev bounds of Theorem 2
-- statement:
--   Consider the regime-change global game of Section 5 with noise level $\varsigma>0$ satisfying Assumption 3, and suppose the prior $P_\theta$ (density $p$, mean $\mu$) has finite variance $\operatorname{var}(\theta)=\int(\theta-\mu)^2p(\theta)\,d\theta$. Let all dissidents play the cutoff strategy $s(x')=\mathbf 1\{x'<x\}$, with aggregate attack $A(\theta)=\int s(\theta+\varsigma e)q(e)\,de$, and let $\hat\theta$ be its regime-change threshold: $\theta\le A(\theta)$ if and only if $\theta\le\hat\theta$. Then:
--
--   1. The survival probability of the regime is one minus the prior mass of the threshold,
--   $$
--   f(s)=P_\theta\bigl(A(\theta)\le\theta\bigr)=1-P_\theta(\hat\theta)=1-\int_{-\infty}^{\hat\theta}p(\theta)\,d\theta .
--   $$
--   2. For every $\eta>0$, if $\hat\theta<\mu-\eta$ then
--   $$
--   f(s)\ \ge\ 1-\frac{\operatorname{var}(\theta)}{\eta^2}.
--   $$
--   3. For every $\eta>0$, if $\hat\theta>\mu+\eta$ then
--   $$
--   f(s)\ \le\ \frac{\operatorname{var}(\theta)}{\eta^2}.
--   $$
--
--   These are the identity $P_\theta(c)=1-P_\theta(\theta^*(c))$ and the two Chebyshev estimates in the proof of Theorem 2 (pp. 36–37 of the source): when the cutoff state lies a fixed distance below (above) the mean strength, the regime survives with probability close to one (zero) once the prior variance is small.
--
--   **Formalization Note** The threshold $\hat\theta$ is supplied through its defining property, as produced by the platform theorem `cutoff_threshold`; the variance is the Lean integral `G.variance`, so its integrability is assumed explicitly.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, pp. 36-37 ("P_θ(c*) = 1 − P_θ(θ*(c*)) > 1 − P_θ(µ−η) ≥ 1 − var(θ)/η²" and "1 − P_θ(θ*(c*)) < 1 − P_θ(µ+η) ≤ var(θ)/η²")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem cutoff_survival_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (x θh : ℝ) (hθh : ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh)
    {η : ℝ} (hη : 0 < η) :
    G.survivalProb ς (RegimeGame.cutoff x).1 = 1 - ∫ θ in Iic θh, G.p θ ∧
    (θh < G.mu - η → 1 - G.variance / η ^ 2 ≤ G.survivalProb ς (RegimeGame.cutoff x).1) ∧
    (G.mu + η < θh → G.survivalProb ς (RegimeGame.cutoff x).1 ≤ G.variance / η ^ 2) := by sorry
