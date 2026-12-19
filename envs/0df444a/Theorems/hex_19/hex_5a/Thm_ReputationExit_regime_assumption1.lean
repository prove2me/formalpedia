-- Prove2me | Theorems.hex_19.hex_5a.Thm_ReputationExit_regime_assumption1
-- name    : ReputationExit.regime_assumption1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:17:07.746007+00:00
-- url     : https://prove2.me/theorems/195ae29b-869d-5b4d-b1f2-db454515b59c
-- title:
--   The regime game satisfies Assumption 1
-- statement:
--   The regime-change game satisfies the paper's Assumption 1 (dominance of the action $0$ for the long-run player), as claimed when the global game is placed in the general model.
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 holds, and a cost function $\kappa$ satisfying the standing assumptions: $\kappa$ is continuous and strictly increasing on $[0, \bar c]$, $\kappa(0) = 0$, and $\kappa(\bar c) > 1$. For an attack profile $\pi$, let $f(\pi) = P_\theta(A_\pi \le \theta)$ be the survival probability, which does not depend on $c$, and let $v(c) = 1 - \kappa(c)$ be the regime's flow payoff on survival. Then for every $\pi$ and every $m \in \mathbb R$:
--
--   1. $\displaystyle \{0\} = \operatorname*{argmax}_{c \in [0, \bar c]} f(\pi)\,[v(c) + m]$;
--   2. $\displaystyle \{0\} = \operatorname*{argmax}_{c \in [0, \bar c]} v(c)$;
--   3. $1 - \kappa(c) < 1 - \kappa(0)$ for every $c \in (0, \bar c]$.
--
--   The key fact is $f(\pi) > 0$. The aggregate attack never exceeds $1$, so every state $\theta \ge 1$ survives, and the prior gives positive mass to $[1, \infty)$. Assumption 1 is what lets the general results of Sections 3–4 (such as Theorem 1) be applied to the global game.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Section 5.1, p. 21: "Note Assumption 1 is satisfied as well as 1−κ(c) < 1−κ(0) for all c > 0"; Assumption 1 stated on p. 8

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem regime_assumption1 (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hκ : G.CostStanding) (π : AttackProfile) (m : ℝ) :
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax,
        G.survivalProb ς π.1 * (1 - G.kappa d + m) ≤ G.survivalProb ς π.1 * (1 - G.kappa c + m)}
      = {0} ∧
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax, 1 - G.kappa d ≤ 1 - G.kappa c} = {0} ∧
    ∀ c ∈ Icc 0 G.cmax, 0 < c → 1 - G.kappa c < 1 - G.kappa 0 := by sorry
