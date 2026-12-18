-- Prove2me | Theorems.hex_0f.hex_a1.Thm_StationaryBipMatching_gain_nonneg
-- name    : StationaryBipMatching.gain_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:36.115291+00:00
-- url     : https://prove2.me/theorems/0fa1fe9d-f5d9-5e21-b8e8-b86dc460e42f
-- title:
--   Gains are nonnegative
-- statement:
--   For every market $M$ and every matching policy $\pi$, the long-run average reward is nonnegative:
--   $$\mathrm{Gain}(\pi) \ge 0.$$
--   This holds because all rewards $r_{i,j}$ are nonnegative.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, model of Section 1.1 (rewards $r_{i,j} \ge 0$)

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- The gain of every matching policy is nonnegative (rewards are nonnegative). -/
theorem gain_nonneg {m k : ℕ} (M : Market m k) (π : MatchingPolicy) : 0 ≤ M.gain π := by sorry

end StationaryBipMatching
