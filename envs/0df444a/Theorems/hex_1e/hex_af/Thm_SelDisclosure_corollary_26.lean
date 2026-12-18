-- Prove2me | Theorems.hex_1e.hex_af.Thm_SelDisclosure_corollary_26
-- name    : SelDisclosure.corollary_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:55.070914+00:00
-- url     : https://prove2.me/theorems/1eaf67b9-b199-5057-82a2-c913e406f3e2
-- title:
--   Corollary 26 — the imitation outcome is receiver-optimal among all equilibria
-- statement:
--   **Corollary 26.** The imitation equilibrium outcome is the receiver-optimal equilibrium outcome: for every perfect Bayesian equilibrium $(\sigma,\beta)$ of the main-text game, the receiver's ex-ante expected utility is at most its value in the imitation equilibrium.
--
--   Differences from the source:
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Corollary 26, p. 43 (PDF 44)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Corollary 26** (Gao, arXiv:2204.07191v3, Corollary 26, p. 43 (PDF 44)). The imitation
equilibrium outcome is the receiver-optimal equilibrium outcome: for every perfect Bayesian
equilibrium `(σ, β)` of the main-text game, the receiver's ex-ante expected utility
`E[u_r(E_{β(·|m)}[θ], θ)]` is at most its value in the imitation equilibrium. -/
theorem corollary_26 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    ∀ (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ), IsPBE G σ' β' →
      eqReceiverPayoff G ur σ' β' ≤ eqReceiverPayoff G ur σ β := by sorry

end SelDisclosure
