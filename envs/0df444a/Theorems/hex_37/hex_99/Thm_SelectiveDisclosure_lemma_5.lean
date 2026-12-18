-- Prove2me | Theorems.hex_37.hex_99.Thm_SelectiveDisclosure_lemma_5
-- name    : SelectiveDisclosure.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:14.833036+00:00
-- url     : https://prove2.me/theorems/379917ec-9a9b-526f-a2b6-a9f52d696702
-- title:
--   Lemma 5 — in the setting of Appendix G.1, u_i ≥ u*_i ≥ u_{i+1} iff u*_i is a local minimum, min{u*_{i+1}, u*_{i−1}} ≥ u*_i
-- statement:
--   In the setting of Appendix G.1 ($\pi_j>0$, $\sum_{j\le k}\pi_j=1$, $u_1\ge\dots\ge u_k$, $u_1>u^*$, $u^*>\sum_j\pi_ju_j$; $u^*_i$ from equation (2), $u^*_0=u^*$, $u^*_k=+\infty$): for every $i\in\{1,\dots,k-1\}$, $u_i\ge u^*_i\ge u_{i+1}$ if and only if $\min\{u^*_{i+1},u^*_{i-1}\}\ge u^*_i$.
--
--   Differences from the source:
--   - reading: Lemma 5 stated inside Appendix G.1 for the interim belief π, with "u₁ > u* > u_k" and "full disclosure is suboptimal at π" → IsG1Setup k πv u uS: π_j > 0, Σ_{j≤k} π_j = 1, u antitone on {1, …, k}, uS < u 1, Σ_j π_j u_j < uS; reason: the lemma is about these reals only; u* > u_k follows from Σ_j π_j u_j < u*, so it is not a separate hypothesis; at i = k − 1 the full-disclosure hypothesis gives u*_{k−1} ≥ u_k
--   - encoding: u*_0 (used at i = 1) and u*_k = +∞ → ustar: equation (2) for 0 ≤ i < k (so u*_0 = u*), ⊤ : EReal at i ≥ k; comparisons in EReal; reason: u*_0 = u* is (2) with empty sums; no subtraction of infinities occurs
--   - encoding: i ∈ {1, …, k − 1}, indices of θ₁, …, θ_k → i : ℕ with 1 ≤ i and i + 1 ≤ k; πv, u : ℕ → ℝ read on {1, …, k}; reason: values outside {1, …, k} are unused
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 5, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_7a.hex_4f.Def_SelectiveDisclosure_ustar

namespace SelectiveDisclosure

/-- **Lemma 5** (arXiv:2601.05914v1, Lemma 5, p. 32, PDF 33), in the setting of Appendix G.1 with
`u*_0 = u*` and `u*_k = +∞`: for `i ∈ {1, …, k − 1}`, `u_i ≥ u*_i ≥ u_{i+1}` if and only if
`min{u*_{i+1}, u*_{i−1}} ≥ u*_i`. -/
theorem lemma_5 (k : ℕ) (πv u : ℕ → ℝ) (uS : ℝ) (hG : IsG1Setup k πv u uS) (i : ℕ)
    (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) :
    ((u i : EReal) ≥ ustar k πv u uS i ∧ ustar k πv u uS i ≥ (u (i + 1) : EReal)) ↔
      min (ustar k πv u uS (i + 1)) (ustar k πv u uS (i - 1)) ≥ ustar k πv u uS i := by sorry

end SelectiveDisclosure
