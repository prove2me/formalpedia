-- Prove2me | Theorems.hex_36.hex_f0.Thm_StationaryBipMatching_stationary_reward_from_tails
-- name    : StationaryBipMatching.stationary_reward_from_tails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:42:59.103484+00:00
-- url     : https://prove2.me/theorems/36f0e1e6-ca03-59b8-8f37-c60cb79f9bc5
-- title:
--   Integrating independent-queue tail estimates for correlated proposals
-- statement:
--   Fix an online type $j$, edge flows $x_{ij}\ge0$, proposal probabilities $p_{ij}$, and independent queues $N_i$ with Poisson means $R_i$. Suppose that at every positive reward threshold $w$ the expected clipped proposal mass is at least $a\sum_{i:r_{ij}\ge w}x_{ij}/\gamma_j$, where $a\ge0$. Then the stationary reward rate of pivotal sampling at type $j$ satisfies
--   $$\gamma_j\mathbb E[\mathrm{ALG}(j,N)]\ge a\sum_i r_{ij}x_{ij}.$$
--   This implication applies to the two LPs with their respective queue means and proposal probabilities.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Section 2.3, pp. 8–9, integration after Claim 2.8 and Fact 2.11; Appendix E.2, p. 45, integration after equation (59).

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.stationary_reward_from_tails {m k : ℕ} (M : Market m k) (x : LPSol m k)
    (p : Fin m → Fin k → ℝ) (R : Fin m → ℝ≥0) (j : Fin k) (a : ℝ)
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x.edge i j) (hp : ∀ i l, 0 ≤ p i l ∧ p i l ≤ 1)
    (htail : ∀ w : ℝ, 0 < w →
      a * ((∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x.edge i j) / M.onRate j) ≤
        ∫ n : Fin m → ℕ, min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * (n i : ℝ))
          ∂(Measure.pi fun i => poissonMeasure (R i))) :
    ENNReal.ofReal (a * M.lpGainSet x {j}) ≤ ENNReal.ofReal (M.onRate j) *
      ∑' q : Fin m → ℕ, ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain p j q := by sorry
