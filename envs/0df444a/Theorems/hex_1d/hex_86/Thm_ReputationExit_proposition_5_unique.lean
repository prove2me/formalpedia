-- Prove2me | Theorems.hex_1d.hex_86.Thm_ReputationExit_proposition_5_unique
-- name    : ReputationExit.proposition_5_unique
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:52.20698+00:00
-- url     : https://prove2.me/theorems/1d86fe40-19ba-547f-b1db-6cface5c682f
-- title:
--   Proposition 5(1): essentially unique cutoff equilibrium of the dissidents' game, indifferent at its cutoff
-- statement:
--   Consider the dissidents' stage game of the regime-change model. Let $\Phi(c,x)=U(c,x,x)$ be the interim gain from attacking at signal $x$ when every other dissident attacks exactly below $x$ and the cost of failure is $c$.
--
--   **Claim.** There is $\tilde\varsigma>0$ with the following property. For every noise level $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds, there is a cutoff function $x^*:(0,\infty)\to\mathbb R$ such that for every $c>0$:
--
--   1. the cutoff strategy $\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies;
--   2. every surviving strategy agrees with it almost everywhere with respect to the law of a dissident's signal;
--   3. $x^*(c)$ is the unique zero of $\Phi(c,\cdot)$, so the marginal dissident is indifferent at the cutoff;
--   4. $\Phi(c,x)>0$ for every $x<x^*(c)$.
--
--   This is the global-games core of Proposition 5, which the source derives from Theorem 1 of Frankel, Morris and Pauzner (2003). Items 3 and 4 are the properties of $\Phi$ used on pp. 35–36 to show that $x^*$ is decreasing in $c$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5(1), pp. 20-21; proof p. 35 (unique equilibrium via Frankel-Morris-Pauzner 2003, Theorem 1; "In equilibrium, it must be that U_i(c,x*(c),x*(c)) = 0"; p. 36 "Φ(c',·) is positive below the lower dominance region and has a unique zero")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

namespace ReputationExit

open MeasureTheory Set

theorem proposition_5_unique (G : RegimeGame) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar : ℝ → ℝ, ∀ c > 0,
        G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
        (∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        (∀ x, G.gain ς c (RegimeGame.cutoff x).1 x = 0 ↔ x = xstar c) ∧
        (∀ x < xstar c, 0 < G.gain ς c (RegimeGame.cutoff x).1 x) := by sorry

end ReputationExit
