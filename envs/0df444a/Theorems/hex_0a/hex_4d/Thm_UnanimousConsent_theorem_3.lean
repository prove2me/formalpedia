-- Prove2me | Theorems.hex_0a.hex_4d.Thm_UnanimousConsent_theorem_3
-- name    : UnanimousConsent.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:54.494488+00:00
-- url     : https://prove2.me/theorems/0a4d5eac-1846-596f-b70d-212dcf20ebbc
-- title:
--   Theorem 3 — positive alignment: some threshold set [θ*, 1] with θ* ≥ 0 solves Problem (P*)
-- statement:
--   **Theorem 3** (Positive alignment). In Section 4 ($u(\theta)=\theta$), if the players' preferences are positively aligned ($v(\theta,\lambda)$ increasing in $\theta$ for every $\lambda$), the optimal test is a threshold test with $\Theta_1^*=[\theta^*,1]$, where $\theta^*\ge0$.
--
--   Formally: there is $\theta^*\ge0$ such that $\Theta\cap[\theta^*,\infty)$ solves Problem (P\*).
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - encoding: u(θ) = θ (Section 4 normalization, p. 16) → E.u θ = θ for θ ∈ Θ; reason: only the values of u on Θ enter
--   - reading: "the optimal test" (a solution Θ*₁ of Problem (P*)) → a solution of Problem (P*) as defined in Theorem 2; reason: Theorem 2 shows that the deterministic binary test of a (P*) solution is an optimal test
--   - reading: "the optimal test is a threshold test" → some solution of (P*) is a threshold set; reason: the universal reading is false when the optimal value is 0: then every feasible zero-value set is optimal
--   - reading: "increasing in θ" → weakly increasing (MonotoneOn on Θ) for every λ ∈ Λ; reason: covers the strict reading; the proof's θ + η v is strictly increasing either way
--   - reading: Θ*₁ = [θ*, 1] → Θ ∩ [θ*, ∞), with θ* > 1 (the empty set) allowed; reason: Definition 3 puts no range on the threshold; ∅ may be the only optimal threshold set when the value is 0
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 3, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes

open MeasureTheory Set

namespace UnanimousConsent

/-- **Theorem 3** (Positive alignment; arXiv:2405.18521v3, p. 16). With `u(θ) = θ` (Section 4),
if the players' preferences are positively aligned, the optimal test is a threshold test with
`Θ₁* = [θ*, 1]`, where `θ* ≥ 0`: some threshold set `Θ ∩ [θ*, ∞)` with `θ* ≥ 0` solves
Problem (P*) (for `θ* > 1` it is `∅`). -/
theorem theorem_3 (E : Env) (hE : E.Standing) (hu : E.UIsState) (hpos : E.PositivelyAligned) :
    ∃ t : ℝ, 0 ≤ t ∧ E.SolvesPStar (thresholdSet t) := by sorry

end UnanimousConsent
