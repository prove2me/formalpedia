-- Prove2me | Theorems.hex_30.hex_7d.Thm_ReputationExit_commitment_set_nonempty_of_band_crossing
-- name    : ReputationExit.commitment_set_nonempty_of_band_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:42:28.548603+00:00
-- url     : https://prove2.me/theorems/307d4bb9-3d87-5683-a3a5-853dc6576d0e
-- title:
--   Existence of $c^*(\varsigma)$ from single crossing on a band of costs
-- statement:
--   This is the existence step for the commitment action in Luo, *Reputation in the Shadow of Exit*, Section 5.2 (pp. 21–22), stated at a **fixed** noise level and separated from Proposition 5.
--
--   Fix a noise level $\varsigma>0$ at which Assumption 3 holds, and suppose the prior has finite variance. For a cost $c$ let
--   $$\Phi(c,y)=\text{gain of attacking at signal }y\text{ when all dissidents use the cutoff }y,$$
--   and let
--   $$V_\varsigma(c)=\min_{\alpha\in N(c)}\frac{S_\alpha(1-\kappa(c))}{1-S_\alpha}$$
--   be the lower commitment value at cost $c$. Here $N(c)$ is the set of Nash attack profiles at $c$ and $S_\alpha$ is the regime's survival probability under $\alpha$. Let $0<c_{lo}\le c_{hi}\le\bar c$, and assume the following.
--
--   1. **Dominance regions.** For every $c\in[c_{lo},c_{hi}]$, the posterior probability of $\theta<0$ exceeds $c/(1+c)$ at every signal $x<-1$, and the posterior probability of $\theta<1$ is below $c/(1+c)$ at every signal $x\ge2$.
--   2. **Single crossing on the band.** For every $c\in[c_{lo},c_{hi}]$ there is $x^*(c)$ with $\Phi(c,y)>0$ for $y<x^*(c)$ and $\Phi(c,y)<0$ for $y>x^*(c)$.
--   3. **The band suffices.** For every cost $d\in[0,\bar c]\setminus[c_{lo},c_{hi}]$ there is a cost $e\in[c_{lo},c_{hi}]$ with $V_\varsigma(d)\le V_\varsigma(e)$.
--
--   Then the set $c^*(\varsigma)$ of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$ is nonempty, i.e. $V_\varsigma$ attains its supremum.
--
--   In the paper, existence of $c^*(\varsigma)$ follows from equilibrium uniqueness (Proposition 5) and continuity of the problem in $c$. This version isolates exactly what the argument uses at one noise level. Single crossing is needed only on a band of costs, and the remaining costs need only be compared with the band. It therefore applies to priors that are not regular everywhere, such as priors that are irregular at finitely many scales, where Proposition 5 cannot be invoked as a black box.
--
--   **Formalization Note.** $V_\varsigma(c)$ is `lowerResp 1 c` of the $\varsigma$-game `fullEnv ς` on the action set $[0,\bar c]$, and $c^*(\varsigma)$ is `commitmentSet ς`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (existence and continuity of the commitment action c*(ς), using Proposition 5)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22 (existence of the commitment action c*(ς)): at a fixed noise level ς, if the cutoff gain Φ(c,·) single-crosses at every cost of a band [c_lo, c_hi] (with the dominance regions at signals < -1 and ≥ 2), and every cost outside the band is weakly beaten by some cost in the band, then the lower Stackelberg set c*(ς) is nonempty. -/
theorem commitment_set_nonempty_of_band_crossing (G : RegimeGame) (hκ : G.CostStanding) {ς : ℝ} (hς : 0 < ς)
    (hA : G.Assumption3 ς) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {clo chi : ℝ} (hclo : 0 < clo) (hchi : clo ≤ chi) (hchim : chi ≤ G.cmax)
    (hdom : ∀ c ∈ Icc clo chi, (∀ x < -1, c / (1 + c) < G.condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)))
    (hcross : ∀ c ∈ Icc clo chi, ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0))
    (hout : ∀ d : (G.fullEnv ς).C, (d : ℝ) ∉ Icc clo chi →
      ∃ e : (G.fullEnv ς).C, (e : ℝ) ∈ Icc clo chi ∧
        (G.fullEnv ς).lowerResp 1 d ≤ (G.fullEnv ς).lowerResp 1 e) :
    (G.commitmentSet ς).Nonempty := by sorry

end ReputationExit
