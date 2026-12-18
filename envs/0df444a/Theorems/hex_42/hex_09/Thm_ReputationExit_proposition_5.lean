-- Prove2me | Theorems.hex_42.hex_09.Thm_ReputationExit_proposition_5
-- name    : ReputationExit.proposition_5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:40.881855+00:00
-- url     : https://prove2.me/theorems/4209d769-82ea-5c3c-839d-a899df8e00c1
-- title:
--   Proposition 5 — essentially unique cutoff play and monotone success threshold
-- statement:
--   There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds there are functions $x^*,\theta^*$ with: (1) for every $c>0$ the cutoff strategy $1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal; (2) $\theta^*$ is strictly decreasing on $(0,\infty)$, and for every $c>0$ and $\theta$, $\int 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ge\theta$ iff $\theta\le\theta^*(c)$.
--
--   Differences from the source:
--   - reading: "(essentially) unique" → equality almost everywhere under the signal law; reason: the cutoff signal itself is a null tie
--   - encoding: a unit continuum of dissidents and their strategies → measurable attack profiles pi: R -> [0,1] (fraction attacking at each signal); an individual strategy, pure or behavioural, is such a profile; reason: each dissident's payoff depends on the others only through the aggregate attack; iterated deletion is taken over countably many rounds
--   - reading: Assumption 3 (2)-(3) "decreasing in its second argument" → the conditional CDFs are antitone in the conditioning signal; reason: weak monotonicity, the less restrictive reading
-- source:
--   arXiv:2404.18884v8, Proposition 5, pp. 20-21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21: for small noise, cutoff play is the
essentially unique strategy surviving iterated deletion of strictly dominated strategies, and the
success threshold `θ*` is strictly decreasing. -/
theorem proposition_5 (G : RegimeGame) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Ioi 0) ∧
        ∀ c > 0, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
