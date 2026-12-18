-- Prove2me | Theorems.hex_22.hex_2f.Thm_SelDisclosure_lemma_25
-- name    : SelDisclosure.lemma_25
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:54.166172+00:00
-- url     : https://prove2.me/theorems/222f5aad-3a23-5ce9-b1df-2991e5b10862
-- title:
--   Lemma 25 — an imitation equilibrium in which every dataset is imitated by finitely many types
-- statement:
--   **Lemma 25.** In the main-text game there always exists an imitation equilibrium $\sigma^*$ such that, for every complete dataset $\mu f_k\in\mathcal T$, the set $T_{\mu f_k}$ of types that imitate $\mu f_k$ under $\sigma^*$ (including $\mu f_k$ itself) is finite.
--
--   Differences from the source:
--   - encoding: T_{μf_k}: the types that imitate μ f_k under σ*, including μ f_k itself → the set of types (μ ∈ [0,1]) that send μ f_k with positive probability under σ; reason: the type μ f_k adds at most one element, so finiteness is unaffected; imitating a dataset means sending it with positive probability (each type mixes over finitely many messages, PDF 36–37)
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Lemma 25, p. 41 (PDF 42)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Lemma 25** (Gao, arXiv:2204.07191v3, Lemma 25, p. 41 (PDF 42)). In the main-text game
there is an imitation equilibrium `σ*` such that, for every complete dataset `μ f_k ∈ 𝒯`, the
set `T_{μ f_k}` of types that send `μ f_k` with positive probability under `σ*` (the types that
imitate it, together with `μ f_k` itself) is finite. -/
theorem lemma_25 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G) :
    ∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ), IsImitationEq G σ β ∧
      ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin J,
        {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ σ t {dataset G (μ, k)} ≠ 0}.Finite := by sorry

end SelDisclosure
