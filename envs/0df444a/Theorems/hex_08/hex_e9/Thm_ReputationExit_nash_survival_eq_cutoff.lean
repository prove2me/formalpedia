-- Prove2me | Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff
-- name    : ReputationExit.nash_survival_eq_cutoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:43:42.980908+00:00
-- url     : https://prove2.me/theorems/08e97f9f-5584-5457-a2e4-7caf7aecfc20
-- title:
--   Proposition 5 makes $N(c)$ single-valued: every equilibrium has the cutoff's attack and survival
-- statement:
--   Consider the regime-change global game of Section 5 with noise level $\varsigma>0$ satisfying Assumption 3 (Informational Regularity), and let the regime play the pure punishment $c\in C$. Suppose that cutoff play $s(x)=\mathbf 1\{x<x^*\}$ is the essentially unique strategy surviving iterated deletion of strictly dominated strategies at cost $c$, in the sense of Proposition 5(1): every attack profile $\pi$ surviving IDSDS agrees with $s$ almost everywhere with respect to the law of a dissident's signal.
--
--   Then every Nash equilibrium $\pi\in N(c)$ of the dissidents' game induces exactly the same aggregate attack and the same regime-survival probability as the cutoff profile:
--
--   $$
--   A_\pi(\theta)=\int \pi(\theta+\varsigma e)\,q(e)\,de = A_s(\theta)\quad\text{for every }\theta\in\mathbb R,
--   \qquad
--   f(\pi)=P_\theta\bigl(A_\pi(\theta)\le\theta\bigr)=f(s).
--   $$
--
--   This is the statement on p. 21 of the source that Proposition 5 makes $N(c)$ single-valued: Nash equilibria survive IDSDS, so uniqueness among IDSDS survivors pins down every payoff-relevant quantity of an equilibrium. It is used in Theorem 2 to read the survival probability $f(a^*(c^*))$ off the cutoff threshold.
--
--   **Formalization Note** "Essentially unique" is a.e. equality with respect to the signal law $\mathrm{signalLaw}_\varsigma$; under Assumption 3 that law has a strictly positive density, so a.e. equality transfers to Lebesgue measure and hence to the aggregate attack at every $\theta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 21, remark after Proposition 5 ("Proposition 5 implies not only that N(c) is single-valued ...")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory

theorem nash_survival_eq_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (c : C) (xs : ℝ)
    (huniq : ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1)
    (π : AttackProfile) (hπ : π ∈ G.nash ς (PMF.pure c)) :
    (∀ θ, G.attackMass ς π.1 θ = G.attackMass ς (RegimeGame.cutoff xs).1 θ) ∧
      G.survivalProb ς π.1 = G.survivalProb ς (RegimeGame.cutoff xs).1 := by sorry
