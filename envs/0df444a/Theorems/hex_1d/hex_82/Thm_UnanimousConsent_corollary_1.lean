-- Prove2me | Theorems.hex_1d.hex_82.Thm_UnanimousConsent_corollary_1
-- name    : UnanimousConsent.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:41.197669+00:00
-- url     : https://prove2.me/theorems/1d82ec9a-5639-55f5-82d7-39e623a03abd
-- title:
--   Corollary 1 — committing to learn less: full learning {u ≥ 0} is feasible and weakly worse, strictly worse in some environment
-- statement:
--   **Corollary 1.** The principal finds it optimal to commit to "learning less." (p. 13: if the principal fully learns the state, she proposes in the states $\Theta^p_1=\{\theta\mid u(\theta)\ge0\}$, which is analogous to the binary test with proposal states $\Theta^p_1$; fully learning the state may be strictly sub-optimal.)
--
--   Formally: (i) in every environment satisfying the standing assumptions, $\Theta^p_1$ is (P\*)-feasible and $J(\Theta^p_1)\le U(E)$; (ii) in some environment satisfying them, $J(\Theta^p_1)<U(E)$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: "the principal finds it optimal to commit to learning less" (informal) → (i) the full-learning set Θ^p_1 is (P*)-feasible and J(Θ^p_1) ≤ U(E) in every environment; (ii) J(Θ^p_1) < U(E) in some environment; reason: the paragraph after the corollary (p. 13) gives this content: full learning is the proposal set Θ^p_1, weakly and sometimes strictly worse than Θ*₁
--   - encoding: U(E), the payoff under the optimal test → the supremum of J over (P*)-feasible sets; reason: equal to the optimal value of Problem (P) by Theorem 2
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Corollary 1 and the paragraph after it, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar

open MeasureTheory Set

namespace UnanimousConsent

/-- **Corollary 1** (arXiv:2405.18521v3, p. 13). The principal finds it optimal to commit to
"learning less": (i) in every environment, the proposal states under full learning,
`Θ^p_1 = {θ | u(θ) ≥ 0}`, form a (P*)-feasible set that is weakly worse than the optimum `U(E)`;
(ii) in some environment it is strictly worse. -/
theorem corollary_1 :
    (∀ E : Env, E.Standing →
      E.PStarFeasible E.fullLearningSet ∧ E.J E.fullLearningSet ≤ E.optValue) ∧
    ∃ E : Env, E.Standing ∧ E.J E.fullLearningSet < E.optValue := by sorry

end UnanimousConsent
