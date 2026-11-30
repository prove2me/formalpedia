-- Prove2me | Theorems.hex_0a.hex_3a.Thm_FoundationsML_MultiClass_softmax_cross_entropy_excess_risk_calibration
-- name    : FoundationsML.MultiClass.softmax_cross_entropy_excess_risk_calibration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:54.632272+00:00
-- url     : https://prove2.me/theorems/0a3ad1ce-d935-5096-8550-d18b37a9bcd3
-- title:
--   Softmax cross-entropy: excess risk $=\mathrm{KL}(q\|p_f)\ge$ Hellinger$^2$, and $q_m-q_t\le2\sqrt{\Delta W}$ (Zhang §4.4.3)
-- statement:
--   This concerns multinomial logistic regression, i.e. the softmax cross-entropy loss. In Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.3), it is the coupled unconstrained background discriminative method, Eq. (16), with $\psi(u)=-u$, $t(u)=e^u$ and $s(u)=\ln u$. Zhang identifies its probability model $q_c=e^{f^\ast_c}/\sum_ke^{f^\ast_k}$ and its infinite-sample consistency. This theorem makes the consistency quantitative.
--
--   **Setting.** Let $q\in\mathbb R^K$ be a vector of conditional class probabilities with $q_c>0$ for every $c$ and $\sum_cq_c=1$. For scores $f\in\mathbb R^K$, write
--   $$
--   Z(f)=\sum_ke^{f_k},\qquad p_c(f)=\frac{e^{f_c}}{Z(f)}
--   $$
--   for the softmax distribution. The conditional cross-entropy risk is
--   $$
--   W(q,f)=\sum_cq_c\big(\ln Z(f)-f_c\big),
--   $$
--   and $f^\ast_c=\ln q_c$.
--
--   **Statement.** For every $f\in\mathbb R^K$:
--
--   1. (Excess risk is a Kullback–Leibler divergence.)
--   $$W(q,f)-W(q,f^\ast)=\sum_cq_c\ln\frac{q_c}{p_c(f)}=\mathrm{KL}\big(q\,\|\,p(f)\big).$$
--   2. (Hellinger lower bound.)
--   $$\sum_c\Big(\sqrt{q_c}-\sqrt{p_c(f)}\Big)^2\le W(q,f)-W(q,f^\ast).$$
--   3. $f^\ast$ minimizes $W(q,\cdot)$.
--   4. (Calibration.) Let $t$ be a predicted label, $f_t=\max_kf_k$, and let $m$ be a most likely label, $q_m=\max_kq_k$. Then
--   $$q_m-q_t\le2\sqrt{W(q,f)-W(q,f^\ast)} .$$
--
--   Item 4 is a square-root surrogate-regret bound. The conditional excess classification error of the plug-in rule is controlled by the excess cross-entropy, so the softmax loss is classification-calibrated with an explicit rate. Integrating it over $x$ with Jensen's inequality bounds the excess misclassification risk by $2\sqrt{\cdot}$ of the excess cross-entropy risk.
--
--   **Formalization Note.** Labels are `Fin K`. The probabilities $q_c$ are assumed strictly positive so that $f^\ast=\ln q$ is a finite score vector. As Zhang remarks, when some $q_c=0$ the infimum is not attained.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4 Eq. (16) with psi(u)=-u, t(u)=e^u, s(u)=ln u (Section 4.4.3, standard logistic regression model q_c = e^{f*_c}/sum_k e^{f*_k}); quantitative calibration in the sense of Section 4.5 / Theorem 11

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem softmax_cross_entropy_excess_risk_calibration {K : ℕ} (q : Fin K → ℝ) (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, q c * (Real.log (∑ k, Real.exp (f k)) - f c)
    let soft : (Fin K → ℝ) → Fin K → ℝ := fun f c => Real.exp (f c) / ∑ k, Real.exp (f k)
    let fStar : Fin K → ℝ := fun c => Real.log (q c)
    (∀ f, W f - W fStar = ∑ c, q c * Real.log (q c / soft f c)) ∧
    (∀ f, ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2 ≤ W f - W fStar) ∧
    (∀ f, W fStar ≤ W f) ∧
    (∀ f (t m : Fin K), (∀ k, f k ≤ f t) → (∀ k, q k ≤ q m) →
      q m - q t ≤ 2 * Real.sqrt (W f - W fStar)) := by sorry

end FoundationsML.MultiClass
