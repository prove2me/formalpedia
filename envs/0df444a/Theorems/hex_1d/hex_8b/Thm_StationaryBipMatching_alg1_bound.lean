-- Prove2me | Theorems.hex_1d.hex_8b.Thm_StationaryBipMatching_alg1_bound
-- name    : StationaryBipMatching.alg1_bound
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:41:06.285614+00:00
-- url     : https://prove2.me/theorems/1d8b7b16-d9e7-508e-b916-00e15fe21625
-- title:
--   (1 − 1/e) bound for Algorithm 1 (Section 2.3, unnumbered)
-- statement:
--   Algorithm 1, run with an optimal solution $x$ of (TLPon), achieves a $(1-1/e)$-approximation to $\mathrm{OPT}(\mathrm{TLPon})$: its expected average reward is at least $(1-1/e)\sum_{i,j}r_{i,j}x_{i,j}$.
--
--   Differences from the source:
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: x, the optimal (TLPon) solution Algorithm 1 solves for → any optimal (TLPon) solution x passed as a hypothesis; reason: Algorithm 1 uses whichever optimal solution its LP solve returns
--   - reading: sort by decreasing r_{i,j}; match to a proposing node of maximum reward → ties broken by type index then arrival order; the first proposer in that order; reason: the paper leaves ties unspecified; every tie rule gives the same reward
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Section 2.3, unnumbered bound, p. 9

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **The (1 − 1/e) bound for Algorithm 1** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Section 2.3, unnumbered, p. 9):
Algorithm 1 achieves a `(1 − 1/e)`-approximation to `OPT(TLPon)`.

Formalization Note: the expected average reward (`Gain`, the published `averageReward`) of
Algorithm 1 run with an optimal (TLPon) solution `x` is at least `(1 − 1/e)·Σ_{i,j} r_{i,j} x_{i,j}`,
which equals `OPT(TLPon)`. -/
theorem alg1_bound {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    M.gain (M.alg1Policy x) ≥ (((1 - 1 / Real.exp 1) * M.lpGain x : ℝ) : EReal) := by sorry

end StationaryBipMatching
