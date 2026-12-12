-- Prove2me | Theorems.hex_1a.hex_42.Thm_UnivCorrDetect_lemma_23
-- name    : UnivCorrDetect.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:53:28.740388+00:00
-- url     : https://prove2.me/theorems/1a429091-62ac-5150-83ac-2b2ce93e5fd6
-- title:
--   Lemma 23 — positive auxiliary rates $r_l$ with $R_l+r_l<I_l$ and $\sum_{l\in S}r_l>I[S]$
-- statement:
--   Let $L\in\mathbb N$, let $I_l$ ($l\in[L]$) and $J_S$ ($S\subseteq[L]$) be real numbers, and let $(R_1,\dots,R_L)$ satisfy
--   $$0<R_l<I_l\ \ \forall l\in[L]\ \ (115),\qquad \sum_{l\in S}R_l<\sum_{l\in S}I_l-J_S\ \ \forall\,\emptyset\ne S\subseteq[L]\ \ (116).$$
--   Then there are positive numbers $r_1,\dots,r_L$ with
--   $$R_l+r_l<I_l\ \ \forall l\in[L]\ \ (117),\qquad \sum_{l\in S}r_l>J_S\ \ \forall\,\emptyset\ne S\subseteq[L]\ \ (118).$$
--   In the paper $I_l=I(B_l:C_l)_{N(\theta)}$ and $J_S=I[S]_\theta$.
--
--   Differences from the source:
--   - generalization: I(B_l:C_l)_{N(θ)} and I[S]_θ → arbitrary reals I l and J S; reason: the proof uses only (115)–(116); substituting the paper's quantities gives the printed lemma
--   - encoding: [L] and nonempty S ⊂ [L] → Fin L and S : Finset (Fin L) with S.Nonempty; reason: same index sets
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Lemma 23, p. 23

import Mathlib

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Lemma 23, p. 23 (stated for arbitrary reals `I l`, `J S` in place of
`I(B_l:C_l)_{N(θ)}` and `I[S]_θ`): if `0 < R_l < I_l` for every `l ∈ [L]` (Eq. (115)) and
`Σ_{l∈S} R_l < Σ_{l∈S} I_l − J_S` for every nonempty `S ⊆ [L]` (Eq. (116)), then there are positive
`r_1, …, r_L` with `R_l + r_l < I_l` for every `l` (Eq. (117)) and `Σ_{l∈S} r_l > J_S` for every
nonempty `S ⊆ [L]` (Eq. (118)). -/
theorem lemma_23 (L : ℕ) (I : Fin L → ℝ) (J : Finset (Fin L) → ℝ) (R : Fin L → ℝ)
    (h115 : ∀ l, 0 < R l ∧ R l < I l)
    (h116 : ∀ S : Finset (Fin L), S.Nonempty → ∑ l ∈ S, R l < ∑ l ∈ S, I l - J S) :
    ∃ r : Fin L → ℝ, (∀ l, 0 < r l) ∧ (∀ l, R l + r l < I l) ∧
      (∀ S : Finset (Fin L), S.Nonempty → J S < ∑ l ∈ S, r l) := by sorry

end UnivCorrDetect
