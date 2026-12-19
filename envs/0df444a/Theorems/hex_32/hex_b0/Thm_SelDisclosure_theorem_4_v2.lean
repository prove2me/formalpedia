-- Prove2me | Theorems.hex_32.hex_b0.Thm_SelDisclosure_theorem_4_v2
-- name    : SelDisclosure.theorem_4_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:33:09.885571+00:00
-- url     : https://prove2.me/theorems/32b0d3fd-f861-5060-b19f-a223abf0dc3b
-- title:
--   Theorem 4 — separation: upper pools are weakly improving, lower pools strictly worsening
-- statement:
--   **Theorem 4 (Separation).** In an imitation equilibrium of the main-text game, for every payoff $v$ and every collection of messages $M$: if the upper pool $\bar T=U(\hat{\boldsymbol\mu}(v))\setminus U(M)$ of the payoff frontier $\hat{\boldsymbol\mu}(v)$ has positive prior mass then $u_{pool}(\bar T)\ge v$, and if the lower pool $\underline T=U(M)\setminus U(\hat{\boldsymbol\mu}(v))$ has positive prior mass then $u_{pool}(\underline T)<v$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - encoding: a nonempty pool T → a pool of positive prior mass `0 < typeLaw G T`; reason: E_q[θ | t ∈ T] is undefined on a nonempty set of prior mass zero (e.g. a single type); only those undefined cases are excluded
--   - generalization: v in the domain [0, θ_J] of μ̂ → every real v; reason: for v ≤ θ_1 the frontier is {0} (U(μ̂(v)) is every type, the lower pool is empty and the upper pool's value is ≥ θ_1 ≥ v) and for v > θ_J it is empty (the upper pool is empty and every pool's value is ≤ θ_J < v), so the extra cases hold trivially and the statement specializes to the source's range
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`); reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset, and clause (b) at $\mu=0$ would force $\hat u_j(0)=\theta_1$ for all $j$; excluded cases: none (the types with $\mu=0$ have prior mass zero)
--   - reading: upper set $U(\hat{\boldsymbol\mu}(v))$ of the frontier $\{\hat\mu_k(v)f_k\}_k$, $\hat\mu_k(v)=\min\{\mu:\hat u_k(\mu)\ge v\}$ → the set of types that can send some complete dataset $\mu f_k$ with $\hat u_k(\mu)\ge v$ (`upperSet G (frontier_v2 G β v)`); reason: the two sets coincide whenever the minima are attained; a minimum can fail to be attained at $\mu=0$ (for a state with an outcome that no other state produces, $\hat u_k(\mu)=\theta_k$ for every $\mu>0$ while $\hat u_k(0)$ is lower), and then the infimum $0$ would put the empty message, which every type can send, into the frontier; excluded cases: none
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.theorem_4`, which was disproved as formalized (the counterexample uses a zero-probability state together with a burden of proof whose infimum is not attained, which puts the empty message into the frontier). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 4 with Definitions 3.1–3.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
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
`μ̂ : [0, θ_J] → ℝ^J`; outside `[θ_1, θ_J]` both clauses hold trivially).

**Formalization Note (v2).** The game is assumed regular (`Regular`), the equilibrium notion is
`IsImitationEq_v2`, and `U(μ̂(v))` is the set of types that can send some complete dataset `μ f_k`
with `û_k(μ) ≥ v` (`upperSet G (frontier_v2 G β v)`); it equals the upper set of `{μ̂_k(v) f_k}`
whenever the minima `μ̂_k(v)` are attained. Supersedes `theorem_4`. -/
theorem theorem_4_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (v : ℝ) (M : Set (D → ℝ)) :
    (0 < typeLaw G (upperSet G (frontier_v2 G β v) \ upperSet G M) →
      v ≤ poolValue G (upperSet G (frontier_v2 G β v) \ upperSet G M)) ∧
    (0 < typeLaw G (upperSet G M \ upperSet G (frontier_v2 G β v)) →
      poolValue G (upperSet G M \ upperSet G (frontier_v2 G β v)) < v) := by sorry

end SelDisclosure
