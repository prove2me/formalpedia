-- Prove2me | Theorems.hex_00.hex_14.Thm_AuctionsExperiments_lemma_1
-- name    : AuctionsExperiments.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:03.879612+00:00
-- url     : https://prove2.me/theorems/0014be30-6c51-589a-bd89-7c488fa20299
-- title:
--   Lemma 1 — accuracy is equivalent to b_θ(b̂_θ⁻¹(b)) increasing in θ
-- statement:
--   Let $(b_\theta)$ and $(\hat b_\theta)$ be two families of bidding functions, each continuous, strictly increasing and nonnegative on $I_\theta$ (for instance the equilibrium bidding functions of two auctions), with bid distributions $G_\theta$, $\hat G_\theta$ (the laws of $b_\theta(v)$, $\hat b_\theta(v)$ for $v\sim F_\theta$). Then $G$ is more accurate than $\hat G$ if and only if $b_\theta(\hat b_\theta^{-1}(b))\ge b_{\theta'}(\hat b_{\theta'}^{-1}(b))$ for all states $\theta>\theta'$ in $\Theta$ and all bids $b\in\mathbb R_+$, where $\hat b_\theta^{-1}$ is the left inverse of footnote 7 and $b_\theta(\overline v_\theta)=\lim_{v\to\overline v_\theta}b_\theta(v)$.
--
--   Differences from the source:
--   - generalization: “any two auctions with equilibrium bidding functions” → any two families of bidding functions that are continuous, strictly increasing and nonnegative on I_θ; reason: the proof (Appendix A.1) uses only these properties; equilibrium bidding functions have them, so the source statement is the special case
--   - encoding: b_θ(v̄_θ) := lim_{v→v̄_θ} b_θ(v) (footnote 7) → extBid in EReal: β θ v for v < v̄_θ, sup_{I_θ} β θ (possibly +∞) at v̄_θ; reason: the limit of an increasing function is its supremum, which may be +∞
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Lemma 1, p. 12

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma 1 (arXiv:2609.21168v1, p. 12), stated for any two families of bidding functions that
are continuous, strictly increasing and nonnegative on `I_θ` (in particular, for equilibrium
bidding functions of any two auctions): `G` is more accurate than `Ĝ` if and only if
`b_θ(b̂_θ⁻¹(b)) ≥ b_θ'(b̂_θ'⁻¹(b))` for all states `θ > θ'` and bids `b ∈ ℝ_+`, with the left
inverse of footnote 7 and `b_θ(v_high θ) := lim_{v → v_high θ} b_θ(v)`. -/
theorem lemma_1 (E : ValueFamily) (b b' : ℝ → ℝ → ℝ)
    (hb : ∀ θ ∈ E.Θ, ContinuousOn (b θ) (E.I θ) ∧ StrictMonoOn (b θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b θ v)
    (hb' : ∀ θ ∈ E.Θ, ContinuousOn (b' θ) (E.I θ) ∧ StrictMonoOn (b' θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b' θ v) :
    MoreAccurate E.Θ (bidLaw E b) (bidLaw E b') ↔
      ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' < θ → ∀ x : ℝ, 0 ≤ x →
        extBid E b θ' (leftInv E b' θ' x) ≤ extBid E b θ (leftInv E b' θ x) := by sorry

end AuctionsExperiments
