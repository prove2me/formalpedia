-- Prove2me | Theorems.hex_32.hex_40.Thm_ReputationExit_theorem_2_markov_gap_of_sign_changes
-- name    : ReputationExit.theorem_2_markov_gap_of_sign_changes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:35:47.490758+00:00
-- url     : https://prove2.me/theorems/3240174e-b70e-57cf-82cf-ec9988c925b6
-- title:
--   Three sign changes of the cutoff gain break $\underline U^M = V^*$
-- statement:
--   A sufficient condition for the conclusion $\underline U^M=V^*$ of Theorem 2 (1) in Luo, *Reputation in the Shadow of Exit* (p. 22) to **fail** at a fixed noise level.
--
--   **Setting.** Fix a regime game satisfying Assumption 3 at noise level $\varsigma>0$, with a prior of finite variance. Fix a commitment action $c^*>0$ with $\kappa(c^*)<1$. Consider the reputation environment $E$ with long-run action set $C=\{0,c^*\}$, and write
--   $$\Phi(y)=\text{gain}_{c^*}\big(\text{cutoff }y,\;y\big)$$
--   for the interim gain from attacking, at signal $y$, when every dissident attacks exactly below the cutoff $y$.
--
--   **Statement.** Suppose that
--   1. there are $y_1<y_2<y_3$ with $\Phi(y_1)>0$, $\Phi(y_2)<0$, $\Phi(y_3)>0$;
--   2. every Nash response $\pi\in N(c^*)$ has survival probability $f(\pi)\le\bar s$ for some $\bar s<1$.
--
--   Then the lowest and highest repeated values at $c^*$ differ:
--   $$\min_{\pi\in N(c^*)}\frac{f(\pi)\,(1-\kappa(c^*))}{1-f(\pi)}\;<\;\max_{\pi\in N(c^*)}\frac{f(\pi)\,(1-\kappa(c^*))}{1-f(\pi)} .$$
--   Consequently, whenever the Markov payoff set equals the set of these repeated values and $V^*$ equals the upper value at $c^*$ (the pooling description of Markov equilibria, [theorem_2_markov_pooling](p2m:theorem/d95bac05-b9bf-5236-be55-d90ca4339697)), one has
--   $$\underline U^M<V^* .$$
--
--   This isolates what remains to be checked to refute Theorem 2 (1) for a given noise density and prior family: hypothesis 2 follows from the general survival bounds, so the question reduces to whether the symmetric cutoff gain $\Phi$ can change sign three times at arbitrarily small noise.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2 (1), p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2 (1), p. 22: the identity `U^M = V^*` fails as soon as the symmetric cutoff gain at `c*` changes sign three times (`+, -, +`): two Nash cutoffs with different survival probabilities give different repeated values, so the lowest Markov payoff is strictly below the upper Stackelberg payoff. -/
theorem theorem_2_markov_gap_of_sign_changes (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) (cstar : ℝ) (hc0 : 0 < cstar)
    (hκ : G.kappa cstar < 1) (sbar : ℝ) (hsbar : sbar < 1)
    (y1 y2 y3 : ℝ) (h12 : y1 < y2) (h23 : y2 < y3)
    (g1 : 0 < G.gain ς cstar (RegimeGame.cutoff y1).1 y1)
    (g2 : G.gain ς cstar (RegimeGame.cutoff y2).1 y2 < 0)
    (g3 : 0 < G.gain ς cstar (RegimeGame.cutoff y3).1 y3) :
    let E := G.toEnv ς {0, cstar} (by simp)
    let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
    (∀ π ∈ E.resp (PMF.pure cs), E.surv π cs ≤ sbar) →
    E.lowerResp 1 cs < E.upperResp 1 cs ∧
      ∀ p0 : ℝ, E.markovPayoffs cs 1 p0 = (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) →
        E.upperStackelberg 1 = E.upperResp 1 cs → E.lowerMarkov cs 1 p0 < E.upperStackelberg 1 := by sorry

end ReputationExit
