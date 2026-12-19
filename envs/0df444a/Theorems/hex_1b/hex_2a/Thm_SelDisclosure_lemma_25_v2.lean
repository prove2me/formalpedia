-- Prove2me | Theorems.hex_1b.hex_2a.Thm_SelDisclosure_lemma_25_v2
-- name    : SelDisclosure.lemma_25_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:48.980666+00:00
-- url     : https://prove2.me/theorems/1b2aa80a-1030-54bd-a51f-7a8102feb294
-- title:
--   Lemma 25 — an imitation equilibrium in which every dataset is imitated by finitely many types
-- statement:
--   **Lemma 25.** In the main-text game there always exists an imitation equilibrium $\sigma^*$ such that, for every complete dataset $\mu f_k\in\mathcal T$ with $\mu\in(0,1]$, the set $T_{\mu f_k}$ of types that imitate $\mu f_k$ under $\sigma^*$ (including $\mu f_k$ itself) is finite.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - encoding: T_{μf_k}: the types that imitate μ f_k under σ*, including μ f_k itself → the set of types (μ ∈ [0,1]) that send μ f_k with positive probability under σ; reason: the type μ f_k adds at most one element, so finiteness is unaffected; imitating a dataset means sending it with positive probability (each type mixes over finitely many messages, PDF 36–37)
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`); reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset, and clause (b) at $\mu=0$ would force $\hat u_j(0)=\theta_1$ for all $j$; excluded cases: none (the types with $\mu=0$ have prior mass zero)
--   - correction: every complete dataset $\mu f_k\in\mathcal T$ → those with $\mu\in(0,1]$; reason: the dataset with $\mu=0$ is the empty message, which is the same message for every state and can be sent by every type; excluded cases: the empty dataset
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.lemma_25`, which was disproved as formalized (in the counterexample two states have the same distribution f_j, so a type that must play a message other than its own dataset cannot do so by imitating the other state). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Lemma 25, p. 41 (PDF 42)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Lemma 25** (Gao, arXiv:2204.07191v3, Lemma 25, p. 41 (PDF 42)). In the main-text game
there is an imitation equilibrium `σ*` such that, for every complete dataset `μ f_k ∈ 𝒯`, the
set `T_{μ f_k}` of types that send `μ f_k` with positive probability under `σ*` (the types that
imitate it, together with `μ f_k` itself) is finite.

**Formalization Note (v2).** The game is assumed regular (`Regular`), the equilibrium notion is
`IsImitationEq_v2`, and the imitated datasets are the `μ f_k` with `μ ∈ (0,1]`. Supersedes
`lemma_25`. -/
theorem lemma_25_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) :
    ∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ), IsImitationEq_v2 G σ β ∧
      ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin J,
        {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ σ t {dataset G (μ, k)} ≠ 0}.Finite := by sorry

end SelDisclosure
