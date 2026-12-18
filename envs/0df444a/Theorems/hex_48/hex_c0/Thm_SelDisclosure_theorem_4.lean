-- Prove2me | Theorems.hex_48.hex_c0.Thm_SelDisclosure_theorem_4
-- name    : SelDisclosure.theorem_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:39.683049+00:00
-- url     : https://prove2.me/theorems/48c004c0-50f2-55ec-96df-934d74ba858e
-- title:
--   Theorem 4 — separation: upper pools are weakly improving, lower pools strictly worsening
-- statement:
--   **Theorem 4 (Separation).** In an imitation equilibrium of the main-text game, for every payoff $v$ and every collection of messages $M$: if the upper pool $\bar T=U(\hat{\boldsymbol\mu}(v))\setminus U(M)$ of the payoff frontier $\hat{\boldsymbol\mu}(v)$ has positive prior mass then $u_{pool}(\bar T)\ge v$, and if the lower pool $\underline T=U(M)\setminus U(\hat{\boldsymbol\mu}(v))$ has positive prior mass then $u_{pool}(\underline T)<v$.
--
--   Differences from the source:
--   - encoding: a nonempty pool T → a pool of positive prior mass `0 < typeLaw G T`; reason: E_q[θ | t ∈ T] is undefined on a nonempty set of prior mass zero (e.g. a single type); only those undefined cases are excluded
--   - generalization: v in the domain [0, θ_J] of μ̂ → every real v; reason: for v ≤ θ_1 the frontier is {0} (U(μ̂(v)) is every type, the lower pool is empty and the upper pool's value is ≥ θ_1 ≥ v) and for v > θ_J it is empty (the upper pool is empty and every pool's value is ≤ θ_J < v), so the extra cases hold trivially and the statement specializes to the source's range
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 4 with Definitions 3.1–3.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Theorem 4** (Separation; Gao, arXiv:2204.07191v3, Theorem 4 with Definitions 3.1–3.2,
p. 17 (PDF 18)). In an imitation equilibrium of the main-text game, for every payoff `v` and
every collection of messages `M`: the upper pool `T̄ = U(μ̂(v)) \ U(M)` of the payoff frontier
`μ̂(v)`, if it has positive prior mass, has pooled value `u_pool(T̄) ≥ v`; the lower pool
`T̲ = U(M) \ U(μ̂(v))`, if it has positive prior mass, has `u_pool(T̲) < v`.

Formalization note: "nonempty" pools are read as pools of positive prior mass (the pooled value
`E_q[θ | t ∈ T]` is undefined on a null set); `v` ranges over all reals (the source writes
`μ̂ : [0, θ_J] → ℝ^J`; outside `[θ_1, θ_J]` both clauses hold trivially). -/
theorem theorem_4 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (v : ℝ) (M : Set (D → ℝ)) :
    (0 < typeLaw G (upperSet G (frontier G β v) \ upperSet G M) →
      v ≤ poolValue G (upperSet G (frontier G β v) \ upperSet G M)) ∧
    (0 < typeLaw G (upperSet G M \ upperSet G (frontier G β v)) →
      poolValue G (upperSet G M \ upperSet G (frontier G β v)) < v) := by sorry

end SelDisclosure
