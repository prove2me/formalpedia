-- Prove2me | Theorems.hex_22.hex_c4.Thm_StationaryBipMatching_claim_2_6
-- name    : StationaryBipMatching.claim_2_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:41.690961+00:00
-- url     : https://prove2.me/theorems/22c41866-bb7b-53e4-9159-9215107cedb5
-- title:
--   Claim 2.6 — Algorithm 1's queues dominate the independent Markov chains
-- statement:
--   Let $x$ be an optimal solution of (TLPon) and run Algorithm 1 with it. The queue-length process $Q(t)$ of Algorithm 1 stochastically dominates the independent Markov chains $Q^{\rm ind}(t)$ of Definition 2.5 (both started empty), in the sense of Definition C.1. In particular, for every stationary distribution $\pi^{\rm ind}$ of $Q^{\rm ind}$ and every online type $j$, $\gamma_j\,\mathbb E_{Q\sim\pi}[\mathrm{ALG}(j,Q)]\ge\gamma_j\,\mathbb E_{Q\sim\pi^{\rm ind}}[\mathrm{ALG}(j,Q)]$, where $\mathrm{ALG}(j,Q)$ is the expected instantaneous gain of Algorithm 1 when $j$ arrives in state $Q$ and the stationary expectation under Algorithm 1 is the long-run ($\liminf$) value of $\mathbb E[\mathrm{ALG}(j,Q(t))]$.
--
--   Differences from the source:
--   - reading: Definition C.1: a coupled Markov chain with the marginal distributions of A and B → a coupled pure-jump system on the seed space whose coordinates have the finite-dimensional distributions of Q^ind and of Algorithm 1's queue-length process, ordered for all t ≥ 0 a.s.; reason: a Markov chain with finitely many transition types is a pure-jump system; marginal laws of processes are compared through finite-dimensional distributions
--   - reading: E_{Q∼π}[ALG(j,Q)], π the stationary distribution of Algorithm 1's chain → liminf_t E[ALG(j, Q(t))] for the queue-length process started empty; reason: π is the limit law (Claim A.4); the liminf form needs no separate existence statement
--   - reading: π^ind, the stationary distribution of Q^ind → any stationary probability mass function of Q^ind; reason: Corollary 2.7 shows it is unique
--   - reading: x, the optimal (TLPon) solution Algorithm 1 solves for → any optimal (TLPon) solution x passed as a hypothesis; reason: Algorithm 1 uses whichever optimal solution its LP solve returns
--   - reading: sort by decreasing r_{i,j}; match to a proposing node of maximum reward → ties broken by type index then arrival order; the first proposer in that order; reason: the paper leaves ties unspecified; every tie rule gives the same reward
--   - encoding: real expectations of ALG(j,Q) ≥ 0 → ℝ≥0∞-valued lower integrals and sums; reason: nonnegative quantities; avoids integrability junk
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.6, p. 7; Definition C.1, p. 30

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Claim 2.6** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.6, p. 7). The evolution of `Q(t)` stochastically
dominates that of the independent Markov chains `Q^ind(t)`. In particular, letting `ALG(j,Q)` be
the expected instantaneous gain of Algorithm 1 when online type `j` just arrived and there are
`Q_i` nodes of type `i` available for every `i`, `γ_j E_{Q∼π}[ALG(j,Q)] ≥ γ_j E_{Q∼π^ind}[ALG(j,Q)]`.

Formalization Note: `Q(t)` is the queue-length process of Algorithm 1 (run with an optimal
(TLPon) solution `x`) on the seed space, started empty; `Q^ind` is the pure-jump chain of
Definition 2.5, started empty; dominance is Definition C.1 (`StochDominated`). `π^ind` is any
stationary distribution of `Q^ind`; `E_{Q∼π}[·]`, the stationary expectation under Algorithm 1's
chain, is read as the long-run limit of `E[ALG(j, Q(t))]` (Claim A.4), stated with `liminf`.
Expectations are in `ℝ≥0∞` (`ALG(j,Q) ≥ 0`). -/
theorem claim_2_6 {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    StochDominated seedLaw (fun t ω => jumpAt (M.indSystem (M.pOn x)) ω t)
      seedLaw (fun t ω => queueLength M (M.alg1Policy x) t ω) ∧
    ∀ π : (Fin m → ℕ) → ℝ, IsStationaryPMF (M.indSystem (M.pOn x)) π → ∀ j : Fin k,
      Filter.liminf (fun t : ℝ => ENNReal.ofReal (M.onRate j) *
          ∫⁻ ω, M.proposalGain (M.pOn x) j (queueLength M (M.alg1Policy x) t ω) ∂seedLaw)
          Filter.atTop ≥
        ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (π q) * M.proposalGain (M.pOn x) j q := by sorry

end StationaryBipMatching
