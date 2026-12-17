-- Prove2me | Theorems.hex_2b.hex_9b.Thm_StationaryBipMatching_lemma_3_13
-- name    : StationaryBipMatching.lemma_3_13
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:21.719203+00:00
-- url     : https://prove2.me/theorems/2b9b72ac-56bb-595d-92c4-1bfc822e0a9e
-- title:
--   Lemma 3.13 — conditional emptiness of j's BOT neighbours
-- statement:
--   On the modified instance, for every online type $j$, in steady state $\Pr\big[\sum_{i\in N^\downarrow_j}Q^{\rm weak}_i=0\,\big|\,TE_j\big]=\mathbb E\Big[\prod_{i\in N^\downarrow_j}\Big(1-\frac{\lambda_i}{\mu_i+\lambda_i}\exp\big(-\sum_{k\in N_i}\gamma_k\theta_{i,k}\big)\Big)\,\Big|\,\bigwedge_{i\in N^\downarrow_j}A_i,\,TE_j\Big]$: the difference of the two sides at time $t$ tends to $0$ as $t\to\infty$.
--
--   Differences from the source:
--   - generalization: the instance produced by Instance Transformation and the binary-queue splitting, with ε' = b⁻¹(2ε) → any WeakSetting: an instance with TOP/BOT twins, a feasible (TLPon) solution and Properties (i), (ii), (iii), (v), with ε ∈ (0, 0.1) and any ε' > 0; reason: the proofs use only these properties; the transformed instance satisfies them, so the statement specializes to the paper's
--   - reading: binary queues (Appendix D.3.1: "if there is some offline vertex in the queue that is not matched yet, the queue cannot grow bigger") → queues hold at most one waiting node; for A_i and t_i a new type-i arrival replaces the waiting node, so the queue is non-empty exactly when the latest arrival is present and not depleted; reason: the proof of Lemma 3.13 (pp. 37–38) uses exactly this: Q_i = 0 iff A_i = 0 or a depletion since the latest arrival; the queue-length law is the same either way
--   - reading: quantities at t_∞, "some time when Q^weak is in steady-state" → the process started empty at time 0, with t → ∞; reason: the stationary law is the limit law of the ergodic chain (Claim A.4)
--   - encoding: conditional probability and expectation given an event → ratios P(E ∩ F)/P(F) and E[·; F]/P(F), with the expectation as a lower integral; reason: the conditioning events have positive probability for t > 0
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.13, p. 17; proof pp. 37–38

import Definitions.hex_46.hex_80.Def_StationaryBipMatching_Weak

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Lemma 3.13** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.13, p. 17).
`Pr[Σ_{i∈N↓_j} Q^weak_i = 0 | TE_j] =
  E[∏_{i∈N↓_j} (1 − λ_i/(μ_i+λ_i) · exp(−Σ_{k∈N_i} γ_k θ_{i,k})) | ⋀_{i∈N↓_j} A_i, TE_j]`.

Formalization Note: the quantities are those of the weakly correlated chains with presence
indicators (`weakAugSystem`) on the modified instance, at time `t`; "in steady state at `t_∞`" is
read as `t → ∞`: the difference of the two conditional quantities (each a ratio
`P(E ∩ F)/P(F)`, resp. `E[·; F]/P(F)`) tends to `0`. -/
theorem lemma_3_13 {m k : ℕ} (S : WeakSetting m k) (j : Fin k) :
    Tendsto (fun t : ℝ =>
      (seedLaw {ω | ∑ i ∈ S.botNbr j, S.qWeak t ω i = 0 ∧ S.te (S.qWeak t ω) j = 1}).toReal /
          (seedLaw {ω | S.te (S.qWeak t ω) j = 1}).toReal -
        (∫⁻ ω in {ω | (∀ i ∈ S.botNbr j, S.presentAt t ω i) ∧ S.te (S.qWeak t ω) j = 1},
            ENNReal.ofReal (∏ i ∈ S.botNbr j, (1 - S.M.offRate i / (S.M.patience i + S.M.offRate i) *
              Real.exp (-(∑ kk ∈ S.nbrOn i, S.M.onRate kk * S.theta t ω i kk)))) ∂seedLaw).toReal /
          (seedLaw {ω | (∀ i ∈ S.botNbr j, S.presentAt t ω i) ∧ S.te (S.qWeak t ω) j = 1}).toReal)
      atTop (nhds 0) := by sorry

end StationaryBipMatching
