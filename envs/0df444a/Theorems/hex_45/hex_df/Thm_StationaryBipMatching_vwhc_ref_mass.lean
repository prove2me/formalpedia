-- Prove2me | Theorems.hex_45.hex_df.Thm_StationaryBipMatching_vwhc_ref_mass
-- name    : StationaryBipMatching.vwhc_ref_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:33.496008+00:00
-- url     : https://prove2.me/theorems/45dfce10-1508-53ab-bf4a-4759c36b50f4
-- title:
--   Reference rewards carry most of the LP gain on VWHC instances
-- statement:
--   Let $x$ be an optimal (TLPon) solution that is $\varepsilon$-VWHC for parameters $(\varepsilon, \varepsilon')$, with $0 < \varepsilon < 1$. Then
--   $$\frac{(1-\varepsilon)^2}{1+\varepsilon}\,\mathrm{LP\text{-}Gain}(x) \le \sum_j \gamma_j\, r^\star_j,$$
--   where $r^\star_j$ is the reference reward of Instance Transformation ($0$ for types that are not hard).
--
--   This lets the bound of Balanced Greedy against the reference rewards be converted into a bound against the LP value, and hence against $\mathrm{OPT}_{\mathrm{on}}$.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Definition 3.4 and Definition 3.6 (p. 11), Observation 3.8

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Observation 3.8 bookkeeping: on an ε-VWHC instance, `Σ_j γ_j r_j` over the hard types
recovers a `(1−ε)²/(1+ε)` fraction of the LP gain. -/
theorem vwhc_ref_mass {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ)
    (hx : M.IsTLPonOptimal x) (hv : M.IsVWHC x ε ε') (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) ^ 2 / (1 + ε) * M.lpGain x ≤ ∑ j, M.onRate j * M.rStar x ε ε' j := by sorry

end StationaryBipMatching
