-- Prove2me | Theorems.hex_06.hex_6f.Thm_ReputationExit_survival_chebyshev
-- name    : ReputationExit.survival_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:56.640332+00:00
-- url     : https://prove2.me/theorems/066ff471-9c94-5f55-826d-ccfee64be024
-- title:
--   Chebyshev bounds on the regime's survival probability
-- statement:
--   Let the regime's strength $\theta$ have a probability density $p$ with mean parameter $\mu$ and finite variance $\operatorname{var}(\theta)=\int(\theta-\mu)^2p(\theta)\,d\theta$. Let $\pi$ be any attack profile of the dissidents, with aggregate attack $A(\theta)$ at strength $\theta$. The regime survives a period with probability
--   $$f=P_\theta\big(A(\theta)\le\theta\big)=\int_{\{A(\theta)\le\theta\}}p(\theta)\,d\theta .$$
--
--   **Claim.** Fix $\eta>0$.
--
--   1. If the regime survives at every strength $\theta\ge\mu-\eta$, then
--   $$f\ \ge\ 1-\frac{\operatorname{var}(\theta)}{\eta^2}.$$
--   2. If the regime falls at every strength $\theta\le\mu+\eta$, then
--   $$f\ \le\ \frac{\operatorname{var}(\theta)}{\eta^2}.$$
--
--   These are the two applications of Chebyshev's inequality in the proof of Theorem 2. When the success threshold $\theta^*(c^*)$ lies a fixed distance below the mean strength, survival tends to $1$ as the variance $\tau$ vanishes. When it lies a fixed distance above, survival tends to $0$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 2, pp. 36-37 (P_θ(c*) = 1 − P_θ(θ*(c*)) > 1 − P_θ(μ−η) ≥ 1 − var(θ)/η², using Chebyshev's inequality; and 1 − P_θ(θ*(c*)) < 1 − P_θ(μ+η) ≤ var(θ)/η²)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

namespace ReputationExit

open MeasureTheory Set

theorem survival_chebyshev (G : RegimeGame) (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hp1 : ∫ θ, G.p θ = 1) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {η : ℝ} (hη : 0 < η) (ς : ℝ) (π : ℝ → ℝ) :
    ((∀ θ, G.mu - η ≤ θ → G.attackMass ς π θ ≤ θ) →
        1 - G.variance / η ^ 2 ≤ G.survivalProb ς π) ∧
    ((∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π θ) →
        G.survivalProb ς π ≤ G.variance / η ^ 2) := by sorry

end ReputationExit
