-- Prove2me | Theorems.hex_3d.hex_79.Thm_FoundationsML_MultiClass_one_vs_all_convex_low_noise_rate
-- name    : FoundationsML.MultiClass.one_vs_all_convex_low_noise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:50:49.561341+00:00
-- url     : https://prove2.me/theorems/3d7925e5-dcdb-5ba3-bc5a-0721d79207cc
-- title:
--   One-vs-all low-noise rate: $\ell(T f)\le\ell_B+c_\varphi^{(2\alpha+2)/(\alpha+2)}(\Delta R)^{(\alpha+1)/(\alpha+2)}c_\gamma^{1/(\alpha+2)}$ (Zhang, Theorem 13)
-- statement:
--   This is Theorem 13 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1237) for the one-vs-all method with a general convex loss. The hypothesis $\varphi'(0)<0$ is stated explicitly, as in the corrected Theorem 11. Under a low-noise condition on the margin between the two largest conditional probabilities, it improves the exponent $1/2$ of Theorem 11 to $(\alpha+1)/(\alpha+2)$.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be convex, differentiable and bounded below, with $\varphi'(0)<0$. Let
--   $$
--   V_\varphi(q)=\inf_f\big[q\varphi(f)+(1-q)\varphi(-f)\big],
--   $$
--   and let $c_\varphi>0$ satisfy, for all $q,q'\in[0,1]$,
--   $$
--   (q-q')^2\le c_\varphi^2\big(2V_\varphi(\tfrac{q+q'}2)-V_\varphi(q)-V_\varphi(q')\big).
--   $$
--   With $\eta_c(x)=P(Y=c\mid X=x)$, a score function $f$ and a measurable maximizing selection $T$, let:
--
--   1. $\Delta W(x)=\sum_c[\eta_c\varphi(f_c)+(1-\eta_c)\varphi(-f_c)-V_\varphi(\eta_c)](x)$ be the pointwise excess surrogate risk of the one-vs-all loss (14);
--   2. $e(x)=\max_c\eta_c(x)-\eta_{T(x)}(x)$ be the pointwise excess $0$–$1$ risk, so $\int e\,d\mu=\ell(T(f))-\ell_B$.
--
--   **Margin condition.** Let $\gamma:\mathcal X\to(0,1]$ be measurable with $\gamma(x)\le\max_k\eta_k(x)-\eta_c(x)$ whenever $\eta_c(x)<\max_k\eta_k(x)$. Zhang's margin between the largest and second-largest conditional probability is such a function. Let $\alpha\ge0$ with $c_\gamma=\mathbb E_X\gamma(X)^{-\alpha}<\infty$.
--
--   **Statement.** If $\Delta W$ is integrable, then
--   $$
--   \ell(T(f))\ \le\ \ell_B+c_\varphi^{\frac{2\alpha+2}{\alpha+2}}\Big(\int\Delta W\,d\mu\Big)^{\frac{\alpha+1}{\alpha+2}}c_\gamma^{\frac1{\alpha+2}} .
--   $$
--
--   For $\alpha=0$ this is Theorem 11, and as $\alpha\to\infty$ the rate becomes linear.
--
--   **Formalization Note.** The margin enters through any measurable lower bound $\gamma\in(0,1]$, which includes Zhang's $\gamma$. The excess surrogate risk is expressed pointwise.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1237, Theorem 13 and its proof (under the assumptions of Theorem 11 with phi'(0)<0 explicit)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset

theorem one_vs_all_convex_low_noise_rate {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hbdd : BddBelow (Set.range φ)) (hd0 : deriv φ 0 < 0)
    (V : ℝ → ℝ) (hV : ∀ q, V q = ⨅ s : ℝ, (q * φ s + (1 - q) * φ (-s)))
    (cφ : ℝ) (hcφ : 0 < cφ)
    (hc : ∀ q q' : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (q - q') ^ 2 ≤ cφ ^ 2 * (2 * V ((q + q') / 2) - V q - V q'))
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x))
    (γ : X → ℝ) (hγm : Measurable γ) (hγ0 : ∀ x, 0 < γ x) (hγ1 : ∀ x, γ x ≤ 1)
    (hγ : ∀ x c, η x c < univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) →
      γ x ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x c)
    (α : ℝ) (hα : 0 ≤ α) (hγi : Integrable (fun x => γ x ^ (-α)) μ)
    (hΔi : Integrable (fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))) μ) :
    let ΔW : X → ℝ := fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    let cγ : ℝ := ∫ x, γ x ^ (-α) ∂μ
    ∫ x, e x ∂μ ≤ cφ ^ ((2 * α + 2) / (α + 2)) * (∫ x, ΔW x ∂μ) ^ ((α + 1) / (α + 2)) *
      cγ ^ (1 / (α + 2)) := by sorry

end FoundationsML.MultiClass
