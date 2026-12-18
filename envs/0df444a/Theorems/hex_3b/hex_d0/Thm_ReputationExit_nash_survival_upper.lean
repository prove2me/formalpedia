-- Prove2me | Theorems.hex_3b.hex_d0.Thm_ReputationExit_nash_survival_upper
-- name    : ReputationExit.nash_survival_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:32:44.7821+00:00
-- url     : https://prove2.me/theorems/3bd00efd-1616-5aed-9e18-b17d3ab9e04c
-- title:
--   Small noise: every equilibrium in $N(\gamma)$, $\operatorname{supp}\gamma\subseteq[0,c_s]$, survives with probability $\le P_\theta(\theta\ge\frac1{1+c_s}-\eta)$
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density. Fix an upper bound $c_s>0$ on the punishments and a margin $\eta>0$. Then there is $\varsigma_0>0$ such that, for every noise level $\varsigma\in(0,\varsigma_0)$ at which Assumption 3 holds, every punishment distribution $\gamma$ supported in $[0,c_s]$, and every Nash equilibrium $\pi\in N(\gamma)$ of the dissidents' game,
--
--   $$
--   f(\pi)=P_\theta\bigl(A_\pi(\theta)\le\theta\bigr)\ \le\ P_\theta\Bigl(\theta\ge\frac1{1+c_s}-\eta\Bigr).
--   $$
--
--   This is the survival upper bound in the proof of the second statement of Theorem 2 (pp. 36–37 of the source): "$1-P_\theta(\theta^*(\sigma^*(h_t)))\le 1-P_\theta(\theta^*(c^*))$", with the critical state $\theta^*(c^*)$ replaced by its small-noise limit $\frac1{1+c^*}$ and $c_s=c^*$. In words: when the government cannot commit to punishments above $c_s$, the regime survives in any equilibrium at most with the prior probability that its strength exceeds (approximately) the risk-dominant threshold $\frac{1}{1+c_s}$ of the harshest feasible punishment. In particular, if $\frac{1}{1+c_s}>\mu$ and the prior variance is small, survival is close to zero (by Chebyshev's inequality) uniformly over all mixed punishment policies, which drives the low continuation payoff in Theorem 2(2).
--
--   **Formalization Note** The mixed punishment $\gamma$ is a probability mass function on a set $C\subseteq[0,c_s]$ of punishments; by linearity, its Nash set coincides with the Nash set at the mean punishment.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, second statement, pp. 36-37 ("1−Pθ(θ∗(σ∗(ht))) ≤ 1−Pθ(θ∗(c∗)) < 1−Pθ(µ+η) ≤ var(θ)/η²"; θ∗(c) = 1/(1+c) in the limit ς → 0)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem nash_survival_upper (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {cs : ℝ} (hcs : 0 < cs) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ {C : Set ℝ}, C ⊆ Set.Icc 0 cs → ∀ (γ : PMF C), ∀ π ∈ G.nash ς γ,
        G.survivalProb ς π.1 ≤ ∫ θ in Ici (1 / (1 + cs) - η), G.p θ := by sorry
