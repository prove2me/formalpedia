-- Prove2me | Theorems.hex_0f.hex_9d.Thm_GaussRepeaterNoGo_forward_record_overlap
-- name    : GaussRepeaterNoGo.forward_record_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:22:01.435505+00:00
-- url     : https://prove2.me/theorems/0f9d5d3b-c2ad-5f83-978e-3475bddae0f1
-- title:
--   Forward-record selection and removal of a positive encoder filter
-- statement:
--   Let the record $x$ have a nonnegative probability density $p(x)$ of integral one. Let $f(x)$ be an integrable unnormalized success score, nonpositive when $p(x)=0$. Fix $d\ge1$ and $0\le\varepsilon\le1$. For almost every record, suppose there are vectors $a_1(x),\dots,a_d(x)$ of norm at most one and nonnegative real weights $h_1(x),\dots,h_d(x)$ with $\sum_i h_i(x)^2=d$. Suppose
--   $$f(x)\le p(x)\left\|\frac1d\sum_i h_i(x)a_i(x)\right\|^2.$$
--   If $\int f\,d\mu>1-\varepsilon$, some record of positive density satisfies
--   $$\left\|\frac1d\sum_i a_i(x)\right\|\ge 1-\varepsilon-\sqrt{2\varepsilon}.$$
--   In the forward-classical entanglement-transmission argument, the $h_i$ are the singular values of the selected encoder filter after normalization and the $a_i$ are diagonal response vectors. This is the norm estimate for removing that positive filter.
-- source:
--   https://arxiv.org/abs/quant-ph/9809010, forward classical communication and entanglement-fidelity argument

import Mathlib

open MeasureTheory

namespace GaussRepeaterNoGo

theorem forward_record_overlap {Ω I E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (p f : Ω → ℝ)
    (a : Ω → I → E) (h : Ω → I → ℝ)
    (hp : Integrable p μ) (hf : Integrable f μ)
    (h_prob : ∫ x, p x ∂μ = 1) (h_avg : 1 - ε < ∫ x, f x ∂μ)
    (hBranch : ∀ᵐ x ∂μ, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0))
    (hData : ∀ᵐ x ∂μ, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧
      (∑ i, (h x i) ^ 2 = (Fintype.card I : ℝ)) ∧
      f x ≤ p x * (‖∑ i, h x i • a x i‖ / (Fintype.card I : ℝ)) ^ 2) :
    ∃ x, 0 < p x ∧
      (1 - ε - Real.sqrt (2 * ε)) * (Fintype.card I : ℝ) ≤ ‖∑ i, a x i‖ := by sorry

end GaussRepeaterNoGo
