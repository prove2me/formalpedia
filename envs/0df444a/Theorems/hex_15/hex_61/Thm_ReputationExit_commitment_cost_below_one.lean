-- Prove2me | Theorems.hex_15.hex_61.Thm_ReputationExit_commitment_cost_below_one
-- name    : ReputationExit.commitment_cost_below_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:05.155652+00:00
-- url     : https://prove2.me/theorems/1561ca39-5070-5fd2-9310-cb988b47f0b2
-- title:
--   Limiting commitment postures cost less than one: $\kappa(c^*)<1$ and $c^*<\bar c$
-- statement:
--   This makes precise a remark in Section 5.1 (*The Global Games Model*) of Luo, *Reputation in the Shadow of Exit* (p. 19). The source assumes $\kappa(\bar c)>1$, "so that the government never chooses the maximally feasible value of punishment". Footnote 19 adds: "Throughout the analysis, we restrict to $\{c:\kappa(c)<1\}$." The theorem shows that this restriction is automatic for every limiting commitment posture.
--
--   Let $G$ be a regime game: punishment levels $c\in[0,\bar c]$ cost the regime $\kappa(c)$, where $\kappa$ is continuous and strictly increasing on $[0,\bar c]$ with $\kappa(0)=0$ and $\kappa(\bar c)>1$. Suppose the prior density $p$ of the regime's strength and the noise density $q$ satisfy the informational regularity conditions of Assumption 3 at some noise level $\varsigma$; only the $\varsigma$-free part (1) of the assumption is used. Let
--   $$c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$$
--   be the set of subsequential limits of lower Stackelberg postures. Then every $c\in c^*(0)$ satisfies:
--
--   1. $\kappa(c)<1$;
--   2. $c<\bar c$; in particular the regime never commits to the maximal punishment.
--
--   This is the fact used in Theorem 2 to guarantee that committing to $c^*$ yields a positive flow payoff $1-\kappa(c^*)$ to the regime.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, p. 19, footnotes 18-19; Section 5.2, p. 21 (definition of c*(0))

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Section 5.1, p. 19, with footnotes 18-19: κ(c̄) > 1 "so that the government never chooses the maximally feasible value of punishment"; "we restrict to {c : κ(c) < 1}". -/
theorem commitment_cost_below_one (G : RegimeGame) (ς : ℝ) (hA3 : G.Assumption3 ς)
    (hκ : ContinuousOn G.kappa (Set.Icc 0 G.cmax) ∧ StrictMonoOn G.kappa (Set.Icc 0 G.cmax) ∧
      G.kappa 0 = 0 ∧ 1 < G.kappa G.cmax)
    (c : ℝ) (hc : c ∈ G.cstarZero) :
    G.kappa c < 1 ∧ c < G.cmax := by sorry

end ReputationExit
