-- Prove2me | Theorems.hex_3f.hex_2c.Thm_FoundationsML_MultiClass_decoupled_exponential_formulation_calibration
-- name    : FoundationsML.MultiClass.decoupled_exponential_formulation_calibration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:31:42.696902+00:00
-- url     : https://prove2.me/theorems/3f2c5e98-e98e-528c-b334-985d46148f05
-- title:
--   Decoupled exponential multi-class loss: unique minimizer $f^*=\ln q$, order preservation, and $q_m-q_t\le2\sqrt{\Delta W}$ (Zhang §4.4.2, Thm 14)
-- statement:
--   This concerns the decoupled exponential formulation of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.2). It is the unconstrained background discriminative method, Eq. (16), with $s(u)=u$, $\psi(u)=-u$ and $t(u)=e^u$. Zhang derives its probability model $q_c=e^{f^\ast_c}$ from the optimality equation (18) and states its order-preserving property and infinite-sample consistency (Theorem 14). This theorem proves those facts and adds an explicit calibration rate.
--
--   **Setting.** Let $q\in\mathbb R^K$ be a vector of conditional class probabilities with $q_c>0$ for every $c$ and $\sum_cq_c=1$. For scores $f\in\mathbb R^K$, the conditional risk is
--   $$
--   W(q,f)=\sum_{c=1}^K\big(e^{f_c}-q_cf_c\big),
--   $$
--   and $f^\ast_c=\ln q_c$.
--
--   **Statement.**
--
--   1. For every $f$,
--   $$W(q,f)-W(q,f^\ast)=\sum_cq_c\,\phi\big(f_c-f^\ast_c\big),\qquad\phi(x)=e^x-1-x .$$
--   2. (Hellinger-type lower bound.) For every $f$,
--   $$\sum_c\Big(\sqrt{e^{f_c}}-\sqrt{q_c}\Big)^2\le W(q,f)-W(q,f^\ast).$$
--   3. $f^\ast$ minimizes $W(q,\cdot)$, and it is the unique minimizer.
--   4. (Order preservation, Zhang's Theorem 14.) If $f$ minimizes $W(q,\cdot)$ and $q_i<q_j$, then $f_i<f_j$.
--   5. (Calibration.) If $f_t=\max_kf_k$ and $q_m=\max_kq_k$, then
--   $$q_m-q_t\le2\sqrt{W(q,f)-W(q,f^\ast)} .$$
--
--   Item 5 bounds the conditional excess classification error of the plug-in rule $\arg\max_kf_k$ by the square root of the excess surrogate risk. This makes the consistency of the decoupled exponential method quantitative, with the same rate as for the normalized softmax model. Each coordinate is estimated separately, yet the unnormalized scores $e^{f_c}$ converge to the class probabilities.
--
--   **Formalization Note.** Labels are `Fin K`. Strict positivity of $q$ ensures that the minimizer $f^\ast=\ln q$ is finite.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4.2, Eqs. (16) and (18) with s(u)=u, psi(u)=-u, t(u)=e^u (probability model q_c = e^{f*_c}), and Theorem 14 (order preserving / ISC)

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem decoupled_exponential_formulation_calibration {K : ℕ} (q : Fin K → ℝ) (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, (Real.exp (f c) - q c * f c)
    let fStar : Fin K → ℝ := fun c => Real.log (q c)
    (∀ f, W f - W fStar =
      ∑ c, q c * (Real.exp (f c - fStar c) - 1 - (f c - fStar c))) ∧
    (∀ f, ∑ c, (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)) ^ 2 ≤ W f - W fStar) ∧
    (∀ f, W fStar ≤ W f) ∧
    (∀ f, (∀ g, W f ≤ W g) → f = fStar) ∧
    (∀ f, (∀ g, W f ≤ W g) → ∀ i j, q i < q j → f i < f j) ∧
    (∀ f (t m : Fin K), (∀ k, f k ≤ f t) → (∀ k, q k ≤ q m) →
      q m - q t ≤ 2 * Real.sqrt (W f - W fStar)) := by sorry

end FoundationsML.MultiClass
