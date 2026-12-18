-- Prove2me | Theorems.hex_47.hex_fd.Thm_StationaryBipMatching_corollary_2_7
-- name    : StationaryBipMatching.corollary_2_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:23.146163+00:00
-- url     : https://prove2.me/theorems/47fdc7d2-65b7-5fb8-934b-a30b0549598c
-- title:
--   Corollary 2.7 — the independent chains are stationary at independent Poissons
-- statement:
--   Let $x$ be an optimal solution of (TLPon). The stationary distribution $\pi^{\rm ind}$ of $Q^{\rm ind}$ has the number of available nodes of type $i$ distributed independently as $\mathrm{Pois}(x_{i,a}/\mu_i)$: the product of these Poisson laws is a stationary distribution of $Q^{\rm ind}$, and it is the only one.
--
--   Differences from the source:
--   - reading: "the stationary distribution π^ind" → the product Poisson pmf is a stationary pmf (global balance) and every stationary pmf equals it; reason: states both the existence the article presupposes and the identification
--   - reading: x, the optimal (TLPon) solution Algorithm 1 solves for → any optimal (TLPon) solution x passed as a hypothesis; reason: Algorithm 1 uses whichever optimal solution its LP solve returns
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Corollary 2.7, p. 7

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Corollary 2.7** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Corollary 2.7, p. 7). The stationary distribution `π^ind`
of the Markov chain `Q^ind(t)` has the number of available nodes of type `i` distributed
independently as `Pois(x_{i,a}/μ_i)`.

Formalization Note: both that the product of the Poisson laws is a stationary distribution of
`Q^ind` (global balance) and that it is the only one. `x` is an optimal (TLPon) solution, as in
Algorithm 1. -/
theorem corollary_2_7 {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    IsStationaryPMF (M.indSystem (M.pOn x))
        (fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}) ∧
    ∀ π : (Fin m → ℕ) → ℝ, IsStationaryPMF (M.indSystem (M.pOn x)) π →
      π = fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i} := by sorry

end StationaryBipMatching
