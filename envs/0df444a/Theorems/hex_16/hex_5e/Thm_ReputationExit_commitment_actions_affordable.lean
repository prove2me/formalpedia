-- Prove2me | Theorems.hex_16.hex_5e.Thm_ReputationExit_commitment_actions_affordable
-- name    : ReputationExit.commitment_actions_affordable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:53:34.011122+00:00
-- url     : https://prove2.me/theorems/165e7385-e69f-5503-a9fe-841eb19d2a55
-- title:
--   Commitment actions are affordable: $\kappa(c^*)<1$ on $c^*(0)$ and on $c^*(\varsigma)$ for small $\varsigma$
-- statement:
--   Footnote 19 of Luo, *Reputation in the Shadow of Exit* (p. 19) says: "Throughout the analysis, we restrict to $\{c:\kappa(c)<1\}$." This theorem shows the restriction loses nothing for the commitment actions the analysis uses.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$. Its cost $\kappa$ satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume the densities satisfy Assumption 3 (Informational Regularity, p. 20) at every noise level $\varsigma\in(0,\varsigma_1)$, for some $\varsigma_1>0$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$, and let $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ (p. 21).
--
--   **Statement.**
--
--   1. Every $c^*\in c^*(0)$ satisfies $\kappa(c^*)<1$.
--   2. There is $\varsigma_0>0$ such that every $c\in c^*(\varsigma)$ with $\varsigma\in(0,\varsigma_0)$ satisfies $\kappa(c)<1$.
--
--   In words: an optimal commitment posture never costs more than the per-period benefit of survival, at least for small noise. So restricting the action space to $\{c:\kappa(c)<1\}$, as in footnote 19, does not change $c^*(0)$, nor $c^*(\varsigma)$ for small $\varsigma$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, footnote 19, p. 19; Assumption 3, p. 20; c*(0) defined on p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, footnote 19, p. 19 ("Throughout the analysis, we restrict to {c : κ(c) < 1}"), justified under Assumption 3 (p. 20): every limit commitment action `c* ∈ c*(0)` is affordable, `κ(c*) < 1`, and so is every lower Stackelberg action `c ∈ c*(ς)` for all small noise `ς`. -/
theorem commitment_actions_affordable (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    (∀ c ∈ G.cstarZero, G.kappa c < 1) ∧
      ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, G.kappa c < 1 := by sorry

end ReputationExit
