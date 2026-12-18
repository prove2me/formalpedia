-- Prove2me | Theorems.hex_05.hex_50.Thm_StationaryBipMatching_theorem_1_1
-- name    : StationaryBipMatching.theorem_1_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:59.159418+00:00
-- url     : https://prove2.me/theorems/055042e0-2a15-571e-b32a-81d52acd1c55
-- title:
--   Theorem 1.1 — polynomial-time (1 − 1/e + δ)-approximation to the optimal online policy
-- statement:
--   There exist a universal constant $\delta>0$ and one polynomial-time algorithm for the online stationary matching problem whose policy is admissible and achieves expected average reward at least $(1-1/e+\delta)\,\mathrm{OPT}_{\rm on}$ on every instance, $\mathrm{OPT}_{\rm on}$ being the optimal online algorithm's value.
--
--   Differences from the source:
--   - reading: "polynomial-time algorithm" (no computation model is fixed) → a real-RAM program (exact arithmetic, exp, a convex-optimisation oracle over a separation routine that must be a valid separation oracle) deciding each arrival within C·(m+k+#available+1)^d steps for every oracle, from the instance data, the arriving type, the types of the available nodes and uniform numbers (one persistent coin per available offline node, as Step 2 of Instance Transformation flips at each offline arrival, then fresh coins); reason: (TLPon) has exp coefficients and 2^|I| constraints and is solved through a separation oracle (Appendix C.2), i.e. in the Grötschel–Lovász–Schrijver oracle model
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: OPT_on, "the solution of a dynamic program solving Bellman's equations" → the published optimalReward: supremum of averageReward over admissible (non-anticipating) policies; reason: the benchmark is the best online policy's value; attainment is not needed
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Theorem 1.1, p. 3 (restated p. 9)

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Theorem 1.1** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Theorem 1.1, p. 3). There exists a polynomial-time algorithm
for the online stationary matching problem that achieves expected average reward at least a
`(1 − 1/e + δ)`-factor of the optimal online algorithm, for some universal constant `δ > 0`.

Formalization Note: `δ` and the program are chosen before the instance. An algorithm is a
program of the real-RAM of `Def_StationaryBipMatching_RealRAM` (exact arithmetic, `exp`, and a
convex-optimisation oracle over a polynomial-time separation routine) that computes each online
decision from the instance data, the arriving type, the types of the available offline nodes and
uniform random numbers (one persistent coin per available offline node, then fresh coins); "polynomial time" is `IsPolyTimeMatching` (each decision within
`C·(m + k + #available + 1)^d` steps). The guarantee must hold for every correct oracle. The
policy must be admissible (non-anticipating), and `Gain` and `OPT_on` are the published
`averageReward` (`liminf_t t⁻¹ E[reward on [0,t]]`) and `optimalReward`. -/
theorem theorem_1_1 : ∃ δ : ℝ, 0 < δ ∧ ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k),
      admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) ≥ ((1 - 1 / Real.exp 1 + δ : ℝ) : EReal) * M.optOn := by sorry

end StationaryBipMatching
