-- Prove2me | Theorems.hex_35.hex_1c.Thm_FoundationsML_MultiClass_confidence_rated_alpha_choice_bound
-- name    : FoundationsML.MultiClass.confidence_rated_alpha_choice_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:00:44.001106+00:00
-- url     : https://prove2.me/theorems/351c717c-1284-5b07-a169-9fc6b33cd627
-- title:
--   Choice $\alpha=\frac12\ln\frac{1+r}{1-r}$ gives $Z\le\sqrt{1-r^2}$ (Schapire–Singer Section 3.1, Eq. (4))
-- statement:
--   This is the derivation in Section 3.1 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 6, which recovers Freund and Schapire's choice of $\alpha_t$. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.** Let $D$ be a probability distribution on $m$ examples: $D(i)\ge0$ and $\sum_iD(i)=1$. Let $u_i=y_ih(x_i)\in[-1,+1]$ be the margins of a weak hypothesis with range $[-1,+1]$. For $\alpha\in\mathbb R$ let
--   $$Z(\alpha)=\sum_iD(i)\,e^{-\alpha u_i},\qquad r=\sum_iD(i)\,u_i.$$
--
--   **Statement.**
--
--   1. Eq. (4). For every $\alpha\in\mathbb R$,
--   $$Z(\alpha)\le\sum_iD(i)\Big(\frac{1+u_i}2e^{-\alpha}+\frac{1-u_i}2e^{\alpha}\Big).$$
--   2. If $|r|<1$ and $\alpha=\tfrac12\ln\frac{1+r}{1-r}$, then
--   $$Z(\alpha)\le\sqrt{1-r^2}.$$
--
--   Combined with the training-error bound $\prod_tZ_t$ (Theorem 1 of the source), this yields Corollary 1, Freund and Schapire's bound $\prod_t\sqrt{1-r_t^2}$. The correlation $r$ plays the role of the edge: for $\{-1,+1\}$-valued hypotheses, $(1-r)/2$ is the weighted error.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 6, Section 3.1, Eq. (4) and the subsequent choice of alpha. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

theorem confidence_rated_alpha_choice_bound (m : ℕ) (D u : Fin m → ℝ) (hD0 : ∀ i, 0 ≤ D i) (hD1 : ∑ i, D i = 1)
    (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ a : ℝ, ∑ i, D i * Real.exp (-(a * u i)) ≤
      ∑ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a)) ∧
    (|∑ i, D i * u i| < 1 →
      ∑ i, D i * Real.exp (-(1 / 2 * Real.log ((1 + ∑ i, D i * u i) / (1 - ∑ i, D i * u i)) * u i)) ≤
        Real.sqrt (1 - (∑ i, D i * u i) ^ 2)) := by sorry

end FoundationsML.MultiClass
