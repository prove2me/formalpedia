-- Prove2me | Theorems.hex_3e.hex_13.Thm_ReputationExit_cstar_zero_no_deterrence
-- name    : ReputationExit.cstar_zero_no_deterrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:50:11.524743+00:00
-- url     : https://prove2.me/theorems/3e13503e-2bff-547a-b194-da8836fd49db
-- title:
--   Without affordable deterrence at the mean, every $c^*\in c^*(0)$ has $\mu<\frac{1}{1+c^*}$ (general priors)
-- statement:
--   This is the "only if" half of the deterrence claim after Theorem 2 in Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22), for a general information structure.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$. Its cost $\kappa$ satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume the prior density $p$ of $\theta$ and the noise density $q$ satisfy Assumption 3 (Informational Regularity, p. 20) at every noise level $\varsigma\in(0,\varsigma_1)$, for some $\varsigma_1>0$. Let $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ be the set of limit commitment actions (p. 21).
--
--   **Statement.** Suppose no affordable action deters at the mean:
--
--   $$
--   \text{for all } c\in[0,\bar c]:\qquad\frac1{1+c}\le\mu\ \Longrightarrow\ \kappa(c)\ge1 .
--   $$
--
--   Then every $c^*\in c^*(0)$ satisfies
--
--   $$
--   \mu<\frac1{1+c^*},
--   $$
--
--   so every limit commitment action falls in the regime-failure case (2) of Theorem 2. Unlike the deterrence direction, no smallness of the prior variance is needed.
--
--   **Formalization Note** `G.cstarZero` is the platform's limsup set $c^*(0)$, `G.CostStanding` is the standing assumption on $\kappa$, and `G.Assumption3 ς` is Assumption 3 at noise level $\varsigma$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion after Theorem 2); Assumption 3, p. 20; c*(0) defined on p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("the regime can only successfully deter rebellion if ... they are, on average, able to deter rebellion at the risk-dominant level"), for a general information structure satisfying Assumption 3 (p. 20) at all small noise levels: if every `c ∈ [0, c̄]` with `1/(1+c) ≤ μ` has `κ(c) ≥ 1`, then every `c* ∈ c*(0)` satisfies `μ < 1/(1+c*)`. -/
theorem cstar_zero_no_deterrence (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hnodet : ∀ c ∈ Set.Icc 0 G.cmax, 1 / (1 + c) ≤ G.mu → 1 ≤ G.kappa c) :
    ∀ c ∈ G.cstarZero, G.mu < 1 / (1 + c) := by sorry

end ReputationExit
