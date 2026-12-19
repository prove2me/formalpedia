-- Prove2me | Theorems.hex_37.hex_a5.Thm_ReputationExit_kinked_cost_commitment_limit
-- name    : ReputationExit.kinked_cost_commitment_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:21:48.033434+00:00
-- url     : https://prove2.me/theorems/37a5a1d8-632d-55ef-adf3-84b28ee59d50
-- title:
--   A kinked cost pins the limit commitment action at $c=1$
-- statement:
--   A kinked cost function pins the limiting commitment action of Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22) at $c=1$, whose survival threshold is $\theta=\frac12$.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>1$, prior density $p$ and cost
--   $$
--   \kappa(c)=\kappa_1\min\{c,1\}^2+B\max\{c-1,0\},
--   $$
--   with $0<\kappa_1\le\frac12$ and $\kappa_1+B(\bar c-1)>1$. Assume Assumption 3 (p. 20) holds at every noise level $\varsigma\in(0,\varsigma_1)$. Write $S(c)=\int_{1/(1+c)}^\infty p$ and $c^*(\varsigma)$ for the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$.
--
--   **Hypotheses on the prior.** There are constants $m,M,U,L$ with:
--
--   1. $p\ge m>0$ on $[\frac12,1]$ and $p\le M$ on $[\frac1{1+\bar c},\frac12]$, where $M\ge0$;
--   2. $\int_{-\infty}^{1/2}p\le U\le\frac12$ and $\int_{-\infty}^{1/(1+\bar c)}p\ge L>0$;
--   3. the cost parameters satisfy
--   $$
--   16\,\kappa_1U<m,\qquad \frac M2+\frac M{4L}+\frac{M^2(\bar c-1)}{8L}<B .
--   $$
--
--   **Statement.**
--
--   1. $\kappa$ satisfies the standing assumptions of p. 19: it is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Moreover $\kappa'(0)=0$ and $\kappa(1)<1$.
--   2. $c^*(0)\subseteq\{1\}$.
--   3. For every $\varepsilon>0$ there is $\varsigma_0>0$ such that $|c-1|<\varepsilon$ for every $\varsigma\in(0,\varsigma_0)$ and every $c\in c^*(\varsigma)$.
--
--   Below the kink the cost is so flat that raising $c$ towards $1$ always pays: it lowers the survival threshold $1/(1+c)$, which raises the limit value $W(c)=S(c)(1-\kappa(c))/(1-S(c))$. Above the kink the cost is so steep that raising $c$ never pays. So $c=1$ is the unique maximizer of $W$ on $[0,\bar c]$. Hypotheses 1–3 involve only ratios such as $m/U$ and $M/L$, so a single cost function works for a whole family of priors whose shape near $[\frac13,1]$ is controlled. This is how the commitment action $c^*=1$ of Theorem 2 (p. 22) can be fixed before the prior's variance.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0) as limit of lower Stackelberg actions; limit value W(c)); cost standing assumptions, p. 19; Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of `c*(0)`), cost standing assumptions p. 19: for the kinked cost `κ₁ min(c,1)² + B max(c-1,0)` with `κ₁` small and `B` large relative to bounds on the prior, `c = 1` is the unique maximizer of the limit value, so `c*(0) ⊆ {1}` and `c*(ς)` concentrates at `1`. -/
theorem kinked_cost_commitment_limit (G : RegimeGame) (κ1 B : ℝ)
    (hk : G.kappa = fun c => κ1 * min c 1 ^ 2 + B * max (c - 1) 0)
    (hcmax : 1 < G.cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hcost : 1 < κ1 + B * (G.cmax - 1))
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (m M U L : ℝ) (hκm : 16 * κ1 * U < m) (hm0 : 0 < m)
    (hm : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 1, m ≤ G.p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Set.Icc (1 / (1 + G.cmax)) (1 / 2 : ℝ), G.p θ ≤ M)
    (hU : ∫ θ in Set.Iio (1 / 2 : ℝ), G.p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Set.Iio (1 / (1 + G.cmax)), G.p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) < B) :
    G.CostStanding ∧ HasDerivAt G.kappa 0 0 ∧ G.kappa 1 < 1 ∧ G.cstarZero ⊆ {1} ∧
      ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, |c - 1| < ε := by sorry

end ReputationExit
