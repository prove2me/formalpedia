-- Prove2me | Theorems.hex_2d.hex_ba.Thm_ReputationExit_lower_stackelberg_payoff_limit
-- name    : ReputationExit.lower_stackelberg_payoff_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:14:17.64666+00:00
-- url     : https://prove2.me/theorems/2dba8c30-d7d6-5815-aeab-08d58b63dda5
-- title:
--   The lower Stackelberg payoff $V^*(\varsigma)$ converges to $\max_{[0,\bar c]} W$ as $\varsigma\to0$
-- statement:
--   This identifies the limit of the regime's Stackelberg payoff in the global game of Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22), as signals become precise.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$, prior density $p$, and cost $\kappa$. The cost satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume Assumption 3 (Informational Regularity, p. 20) holds at every noise level $\varsigma\in(0,\varsigma_1)$. In the $\varsigma$-game with action set $[0,\bar c]$ and $\delta=1$, the regime's lower Stackelberg payoff is
--
--   $$
--   V^*(\varsigma)=\sup_{c\in[0,\bar c]}\ \inf_{\pi\in N_\varsigma(c)}\frac{f(\pi)\,(1-\kappa(c))}{1-f(\pi)} .
--   $$
--
--   Here $N_\varsigma(c)$ is the set of dissident Nash equilibria under commitment $c$, and $f(\pi)$ is the survival probability. Define the limit commitment value
--
--   $$
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)},\qquad S(c)=\int_{1/(1+c)}^\infty p(\theta)\,d\theta .
--   $$
--
--   **Statement.** $W$ attains its maximum on $[0,\bar c]$ at some $\hat c$, and
--
--   $$
--   \lim_{\varsigma\to0^+}V^*(\varsigma)=\max_{c\in[0,\bar c]}W(c)=W(\hat c).
--   $$
--
--   In the limit, the regime's Stackelberg payoff is that of a regime which survives exactly when its strength exceeds the risk-dominant threshold $\frac1{1+c}$ of its chosen posture. This is the benchmark $V^*$ that Theorem 2(1) says the regime attains in the unique Markov equilibrium.
--
--   **Formalization Note** $V^*(\varsigma)$ is `(G.fullEnv ς).lowerStackelberg 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (c*(0), continuity in parameters, Stackelberg payoff in Theorem 2); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22 (the regime's Stackelberg payoff as the global-games perturbation vanishes), under Assumption 3 (p. 20) at all small noise levels: the lower Stackelberg payoff `V*(ς) = sup_c inf_{π ∈ N(c)} f(π)(1-κ(c))/(1-f(π))` of the ς-game converges to `max_{c ∈ [0, c̄]} W(c)`, with `W(c) = S(c)(1-κ(c))/(1-S(c))` and `S(c) = P(θ ≥ 1/(1+c))`. -/
theorem lower_stackelberg_payoff_limit (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    let W : ℝ → ℝ := fun c => (∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
      (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ)
    ∃ chat ∈ Set.Icc 0 G.cmax, (∀ c ∈ Set.Icc 0 G.cmax, W c ≤ W chat) ∧
      Tendsto (fun ς => (G.fullEnv ς).lowerStackelberg 1) (𝓝[>] 0) (𝓝 (W chat)) := by sorry

end ReputationExit
