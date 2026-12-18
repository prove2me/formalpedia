-- Prove2me | Theorems.hex_2c.hex_14.Thm_UnanimousConsent_proposition_1
-- name    : UnanimousConsent.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:57.034406+00:00
-- url     : https://prove2.me/theorems/2c143ec7-ddac-5a88-8f92-eba8f2bab8b4
-- title:
--   Proposition 1 — single test, Section 5 case: if a.e. type is pessimistic ∅ is optimal; otherwise every optimal set is a threshold set a.e.
-- statement:
--   **Proposition 1.** In the Section 5 case ($u(\theta)=\theta$, $v(\theta,\lambda)=\lambda-\theta$, $\lambda>0$), suppose the principal can only use a single test.
--   (a) If $\Pr[\lambda\ge E[\theta]]=0$, then the optimal test is $\Theta_1^*=\emptyset$.
--   (b) If $\Pr[\lambda\ge E[\theta]]>0$, then the optimal test is a threshold test.
--
--   Formally: (a) $\emptyset$ solves (P\*), and every (P\*)-feasible $\Theta_1$ with $G(\Theta_1)>0$ is accepted with probability $0$; (b) (P\*) has a solution, and every solution coincides with a threshold set $\Theta\cap[\hat\theta,\infty)$, $\hat\theta\in\Theta$, up to a $G$-null set.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - encoding: u(θ) = θ, v(θ, λ) = λ − θ, λ > 0 (Section 5, p. 18) → E.IsSec5: these identities on Θ × Λ and 0 < λ for λ ∈ Λ, together with Env.Standing (whose sign condition on v gives λ < 1); reason: only the values on Θ × Λ enter; Λ ⊆ (0, 1) follows as in the paper
--   - reading: "the optimal test" (a solution Θ*₁ of Problem (P*)) → a solution of Problem (P*) as defined in Theorem 2; reason: Theorem 2 shows that the deterministic binary test of a (P*) solution is an optimal test
--   - reading: (a) "the optimal test is Θ*₁ = ∅" → ∅ is optimal, and no feasible proposal set of positive probability is ever accepted; reason: uniqueness fails (rejected zero-value sets are optimal too); the paper's reason (pp. 20, 34) is that the project is never launched
--   - reading: (b) "the optimal test is a threshold test" → every solution is a threshold set up to a G-null set; reason: the proof (pp. 34-35) strictly improves every trustworthy non-threshold set; "up to a null set" is Lemma 2(b)
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Proposition 1, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes

open MeasureTheory Set

namespace UnanimousConsent

/-- **Proposition 1** (arXiv:2405.18521v3, p. 19). In the Section 5 case (`u(θ) = θ`,
`v(θ, λ) = λ − θ`, `λ > 0`), suppose the principal can only use a single test.
(a) If `Pr[λ ≥ E[θ]] = 0`, the optimal test is `Θ₁* = ∅`: `∅` solves Problem (P*), and no
feasible proposal set of positive probability is ever accepted.
(b) If `Pr[λ ≥ E[θ]] > 0`, the optimal test is a threshold test: Problem (P*) has a solution,
and every solution is a threshold set `Θ ∩ [θ̂, 1]` up to a `G`-null set. -/
theorem proposition_1 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    (E.F (Ici (priorMean E.G)) = 0 →
      E.SolvesPStar ∅ ∧ ∀ Θ₁, E.PStarFeasible Θ₁ → 0 < E.G Θ₁ →
        E.F {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} = 0) ∧
    (0 < E.F (Ici (priorMean E.G)) →
      (∃ Θ₁, E.SolvesPStar Θ₁) ∧
        ∀ Θ₁, E.SolvesPStar Θ₁ → ∃ t ∈ stateSpace, E.G (symmDiff Θ₁ (thresholdSet t)) = 0) := by sorry

end UnanimousConsent
