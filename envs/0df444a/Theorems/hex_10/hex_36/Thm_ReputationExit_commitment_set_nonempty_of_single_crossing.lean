-- Prove2me | Theorems.hex_10.hex_36.Thm_ReputationExit_commitment_set_nonempty_of_single_crossing
-- name    : ReputationExit.commitment_set_nonempty_of_single_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:34:51.759754+00:00
-- url     : https://prove2.me/theorems/10365ab5-db00-5f42-861c-5626f66b81e2
-- title:
--   Nonempty commitment sets from single crossing at one noise level
-- statement:
--   A criterion for the commitment set $c^*(\varsigma)$ of Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 21) to be nonempty at a given noise level. It needs single crossing of the cutoff gain only at that noise level, not at all small noise levels.
--
--   **Setting.** Let $G$ be a regime game whose cost $\kappa$ satisfies the standing assumptions of p. 19 ($\kappa$ continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$) and $\kappa'(0)=0$. Assume Assumption 3 (p. 20) holds at every $\varsigma\in(0,\varsigma_1)$ and the prior has a finite second moment, $\int(\theta-\mu)^2p(\theta)\,d\theta<\infty$. For a cost $c$ and a signal $y$ write $\Delta_c(y)$ for the gain from attacking at signal $y$ against the cutoff strategy with cutoff $y$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$.
--
--   **Statement.** There are $r\in(0,\bar c]$ and $\varsigma_0>0$ with the following property. Let $\varsigma\in(0,\varsigma_0)$ be such that for every $c\in[r,\bar c]$ there is $x_c$ with
--   $$
--   \Delta_c(y)>0\ \ (y<x_c),\qquad \Delta_c(y)<0\ \ (y>x_c).
--   $$
--   Then $c^*(\varsigma)\neq\varnothing$.
--
--   The threshold $r$ and the noise bound $\varsigma_0$ depend only on the game. At the given noise level, single crossing is needed only for costs in $[r,\bar c]$. Costs below $r$ are beaten by a fixed cost $c_0>r$ for all small noise, because $\kappa'(0)=0$. So the criterion can be used along a sequence of noise levels at which single crossing is known, even if single crossing fails at other noise levels arbitrarily close to $0$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (commitment set c*(ς) and c*(0)); cost standing assumptions, p. 19; Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 21 (the commitment set `c*(ς)`): with `κ'(0) = 0`, there are `r > 0` and `ς0 > 0` such that `c*(ς)` is nonempty at every `ς < ς0` at which the cutoff gain is single crossing for all costs in `[r, cmax]`. -/
theorem commitment_set_nonempty_of_single_crossing (G : RegimeGame) (hκG : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    ∃ r > 0, r ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (∀ c ∈ Set.Icc r G.cmax, ∃ xs : ℝ,
        (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0)) →
      (G.commitmentSet ς).Nonempty := by sorry

end ReputationExit
