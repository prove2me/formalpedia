-- Prove2me | Theorems.hex_00.hex_b6.Thm_ReputationExit_cstar_zero_maximizes_limit_value
-- name    : ReputationExit.cstar_zero_maximizes_limit_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:09.395013+00:00
-- url     : https://prove2.me/theorems/00b61a86-79ca-5233-8ea5-5a35732ba8d8
-- title:
--   Limit commitment actions $c^*(0)$ maximize the limit value $W(c)=\frac{S(c)(1-\kappa(c))}{1-S(c)}$
-- statement:
--   This makes precise the limit behaviour behind the definition of $c^*(0)$ in Luo, *Reputation in the Shadow of Exit* (p. 21). After defining $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ the source says: "Throughout, I will fix some $c^*\in c^*(0)$ and appeal to continuity of the problem in parameters". It also recalls that $\lim_{\varsigma\to0}x^*(c)=\frac1{1+c}$ is the risk-dominant threshold.
--
--   **Setting.** Consider the regime-change game with action bound $\bar c>0$, cost $\kappa$ (continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$), strength density $p$ and noise density $q$. Assume Assumption 3 holds at every noise level $\varsigma\in(0,\varsigma_1)$. For a cost $c\ge0$ let
--   $$
--   S(c)=P\Big(\theta\ge\frac1{1+c}\Big)=\int_{1/(1+c)}^{\infty}p(\theta)\,d\theta,\qquad
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)}.
--   $$
--   $S(c)$ is the probability that the regime survives when dissidents attack below the risk-dominant threshold, and $W(c)$ is the value of committing to $c$ forever at that survival rate.
--
--   **Statement.** Every limit commitment action maximizes the limit value:
--   $$
--   W(c')\ \le\ W(c)\qquad\text{for all } c\in c^*(0)\text{ and all } c'\in[0,\bar c].
--   $$
--   So $c^*(0)\subseteq\arg\max_{[0,\bar c]}W$. The comparison between $\frac1{1+c^*}$ and $\mu$ in Theorem 2 therefore concerns a maximizer of an explicit function of the primitives $(p,\kappa)$, even though $c^*(0)$ is defined as a limit of equilibrium objects.
--
--   **Formalization Note** `G.cstarZero` is the platform's limsup set $c^*(0)$: the subsequential limits of selections $c_n\in c^*(\varsigma_n)$ with $\varsigma_n\to0^+$, where $c^*(\varsigma)$ consists of the lower Stackelberg actions of the $\varsigma$-game on $C=[0,\bar c]$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (definition of c*(0) and the risk-dominant limit of x*(c)); footnote 22, p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, p. 21: the limit commitment actions `c*(0) = limsup_{ς→0} c*(ς)` maximize the limit commitment value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = P(θ ≥ 1/(1+c))`, over `[0, c̄]` (the "continuity of the problem in parameters" invoked after the definition of `c*(0)`). -/
theorem cstar_zero_maximizes_limit_value (G : RegimeGame) (hκ : G.CostStanding)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∀ c ∈ G.cstarZero, ∀ c' ∈ Set.Icc 0 G.cmax,
      (∫ θ in Set.Ici (1 / (1 + c')), G.p θ) * (1 - G.kappa c') /
          (1 - ∫ θ in Set.Ici (1 / (1 + c')), G.p θ) ≤
        (∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ) := by sorry

end ReputationExit
