-- Prove2me | Theorems.hex_3f.hex_71.Thm_SelDisclosure_lemma_18_v2
-- name    : SelDisclosure.lemma_18_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:21.416343+00:00
-- url     : https://prove2.me/theorems/3f71ba98-cabd-59eb-a836-b4f4881d4879
-- title:
--   Lemma 18 — upper pools of the imitation equilibrium are weakly improving (corrected: frontier notation)
-- statement:
--   **Lemma 18.** In an imitation equilibrium of the game with state-contingent data-mass densities $g_j$ continuous on $\mathbb R$ (Theorem 15's setting), let $\{\tilde\mu_j(v)f_j\}_{j=1}^J$ be the frontier of types achieving a payoff of at least $v$, where $\theta_i<v\le\theta_{i+1}$ for some $i$. Then for every collection of messages $M$,
--   $$\mathbb E_q[\theta\mid t\in U(\{\tilde\mu_jf_j\})\setminus U(M)]\ge v$$
--   whenever $U(\{\tilde\mu_jf_j\})\setminus U(M)$ has positive prior mass.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - correction: display: E_q[θ | t ∈ U({μ_j f_j}) \ U(M)] → the frontier {μ̃_j(v) f_j} in the display; reason: notation typo: the hypothesis and the nonemptiness clause both use the frontier {μ̃_j f_j}, and the proof sets T(v, M) = U({μ̃_j f_j}) \ U(M) (PDF 36); excluded cases: none
--   - encoding: a nonempty pool T → a pool of positive prior mass `0 < typeLaw G T`; reason: E_q[θ | t ∈ T] is undefined on a nonempty set of prior mass zero (e.g. a single type); only those undefined cases are excluded
--   - encoding: the frontier {μ̃_j(v) f_j} of types achieving payoff at least v → `frontier G β v` = {μ̂_j(v) f_j} with μ̂_j(v) = min{μ ∈ [0,1] : û_j(μ) ≥ v} (no message when no μ reaches v); reason: the least state-j mass achieving payoff v is the burden of proof by definition (p. 14)
--   - encoding: θ_i < v ≤ θ_{i+1} for some i → `(∃ i, θ_i < v) ∧ (∃ i, v ≤ θ_i)`; reason: equivalent, since the θ_j are weakly increasing
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`); reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset, and clause (b) at $\mu=0$ would force $\hat u_j(0)=\theta_1$ for all $j$; excluded cases: none (the types with $\mu=0$ have prior mass zero)
--   - reading: upper set $U(\hat{\boldsymbol\mu}(v))$ of the frontier $\{\hat\mu_k(v)f_k\}_k$, $\hat\mu_k(v)=\min\{\mu:\hat u_k(\mu)\ge v\}$ → the set of types that can send some complete dataset $\mu f_k$ with $\hat u_k(\mu)\ge v$ (`upperSet G (frontier_v2 G β v)`); reason: the two sets coincide whenever the minima are attained; a minimum can fail to be attained at $\mu=0$ (for a state with an outcome that no other state produces, $\hat u_k(\mu)=\theta_k$ for every $\mu>0$ while $\hat u_k(0)$ is lower), and then the infimum $0$ would put the empty message, which every type can send, into the frontier; excluded cases: none
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.lemma_18`, which was disproved as formalized (in the counterexample the infimum defining the burden of proof is not attained (the top state is revealed by any positive mass of data), so the frontier contains the empty message and its upper set is the whole type space). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Lemma 18, p. 35 (PDF 36)

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Lemma 18** (upper pools are weakly improving; Gao, arXiv:2204.07191v3, Lemma 18,
p. 35 (PDF 36)). In an imitation equilibrium of the game with continuous state-contingent
densities (Theorem 15's setting), let `{μ̃_j(v) f_j}` be the frontier of types achieving a payoff
of at least `v`, where `θ_i < v ≤ θ_{i+1}` for some `i`. For every collection of messages `M`,
if `U({μ̃_j f_j}) \ U(M)` has positive prior mass, then `E_q[θ | t ∈ U({μ̃_j f_j}) \ U(M)] ≥ v`.

The frontier is `frontier G β v = {μ̂_j(v) f_j}` with `μ̂_j(v) = min{μ : û_j(μ) ≥ v}`, the least
mass of state-`j` data achieving payoff `v`.

**Formalization Note (v2).** The game is assumed regular (`Regular`), the equilibrium notion is
`IsImitationEq_v2`, and the frontier's upper set is the set of types that can send some complete
dataset `μ f_k` with `û_k(μ) ≥ v` (`upperSet G (frontier_v2 G β v)`). Supersedes `lemma_18`. -/
theorem lemma_18_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : GeneralData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (v : ℝ) (hv : (∃ i : Fin J, G.θ i < v) ∧ ∃ i : Fin J, v ≤ G.θ i) (M : Set (D → ℝ))
    (hpos : 0 < typeLaw G (upperSet G (frontier_v2 G β v) \ upperSet G M)) :
    v ≤ poolValue G (upperSet G (frontier_v2 G β v) \ upperSet G M) := by sorry

end SelDisclosure
