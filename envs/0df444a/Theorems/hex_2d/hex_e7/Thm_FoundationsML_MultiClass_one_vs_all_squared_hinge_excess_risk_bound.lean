-- Prove2me | Theorems.hex_2d.hex_e7.Thm_FoundationsML_MultiClass_one_vs_all_squared_hinge_excess_risk_bound
-- name    : FoundationsML.MultiClass.one_vs_all_squared_hinge_excess_risk_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:49:58.368075+00:00
-- url     : https://prove2.me/theorems/2de79d10-21b5-51bd-b4bb-6c2914b05198
-- title:
--   Squared-hinge one-vs-all: $V_\varphi(q)=4q(1-q)$ and $\ell(T f)-\ell_B\le\sqrt{\Delta R/2}$ (Zhang, Remark 12)
-- statement:
--   This is the squared-hinge example of Remark 12 in Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1237), made into a consistency bound via Theorem 11. It covers the truncated least-squares (squared hinge) one-vs-all method.
--
--   **Setting.** Let $\varphi(z)=(1-z)_+^2$, where $u_+=\max(u,0)$. The one-vs-all loss is $\Phi_y(f)=\varphi(f_y)+\sum_{c\neq y}\varphi(-f_c)$. Let $\eta_c(x)=P(Y=c\mid X=x)$, let $f:\mathcal X\to\mathbb R^K$ be a score function, and let $T(x)$ be a measurable selection of a class maximizing $f(x)$. Write:
--
--   1. $\Delta W(x)=\sum_c\big[\eta_c\varphi(f_c)+(1-\eta_c)\varphi(-f_c)-4\eta_c(1-\eta_c)\big](x)$ for the pointwise excess surrogate risk;
--   2. $e(x)=\max_c\eta_c(x)-\eta_{T(x)}(x)$ for the pointwise excess $0$–$1$ risk.
--
--   **Statement.**
--
--   1. For $r\in[0,1]$, $V_\varphi(r)=\inf_s\big[r\varphi(s)+(1-r)\varphi(-s)\big]=4r(1-r)$.
--   2. Pointwise, $e(x)\ge0$ and $2e(x)^2\le\Delta W(x)$.
--   3. If $\Delta W$ is integrable, then
--   $$
--   \ell(T(f))-\ell_B=\int e\,d\mu\ \le\ \sqrt{\tfrac12\int\Delta W\,d\mu} .
--   $$
--
--   Item 1 is the claim in Remark 12. It gives $2V_\varphi(\frac{q+q'}2)-V_\varphi(q)-V_\varphi(q')=2(q-q')^2$, so Theorem 11 applies with $c_\varphi=1/\sqrt2$. The squared hinge has the same constant as plain least squares, although the hinge truncation changes the loss.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1237, Remark 12 (phi(z)=(1-z)_+^2, V(q)=4q(1-q), c_phi=1/sqrt 2) with Theorem 11

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset

theorem one_vs_all_squared_hinge_excess_risk_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let φ : ℝ → ℝ := fun z => (max (1 - z) 0) ^ 2
    let ΔW : X → ℝ := fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - 4 * η x c * (1 - η x c))
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → (⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s))) = 4 * r * (1 - r)) ∧
    (∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ Real.sqrt ((∫ x, ΔW x ∂μ) / 2)) := by sorry

end FoundationsML.MultiClass
