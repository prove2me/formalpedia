-- Prove2me | Theorems.hex_13.hex_a9.Thm_FoundationsML_MultiClass_confidence_rated_optimal_alpha_unique
-- name    : FoundationsML.MultiClass.confidence_rated_optimal_alpha_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:05:45.200235+00:00
-- url     : https://prove2.me/theorems/13a979d1-af7d-553f-8ba8-7b617b76ae36
-- title:
--   Unique $Z$-minimizing $\alpha_t$ and decorrelation under $D_{t+1}$ (Schapire–Singer Theorem 2)
-- statement:
--   This is Theorem 2 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 7 (Section 3.2, "A numerical method for the general case"). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.** On a boosting round, let $D(i)>0$ be the current weights of the $m$ training examples. Let $u_i=y_ih_t(x_i)\in\mathbb R$ be the margins of the chosen real-valued weak hypothesis. The normalization factor as a function of the step size $\alpha$ is
--   $$Z(\alpha)=\sum_iD(i)\,e^{-\alpha u_i}.$$
--
--   **Statement.** Assume the set $\{u_i\}$ contains both a positive and a negative value.
--
--   1. There is a unique $\alpha^\ast\in\mathbb R$ minimizing $Z$.
--   2. For any minimizer $\alpha^\ast$, the reweighted distribution
--   $$D'(i)=\frac{D(i)e^{-\alpha^\ast u_i}}{Z(\alpha^\ast)}$$
--   (which is $D_{t+1}$ when $\alpha_t=\alpha^\ast$) makes $h_t$ uncorrelated with the labels:
--   $$\mathbb E_{i\sim D'}[y_ih_t(x_i)]=\sum_iD'(i)\,u_i=0.$$
--
--   By Theorem 1 of the source, the training error is bounded by $\prod_tZ_t$. So this is the exact greedy choice of $\alpha_t$ for arbitrary real-valued weak hypotheses, and it can be computed by a binary search on the increasing function $Z'$.
--
--   **Formalization Note.** The weights are assumed strictly positive, as they are for every AdaBoost distribution $D_t$. They need not sum to $1$, since normalization does not affect the minimizer.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 7, Section 3.2, Theorem 2. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

theorem confidence_rated_optimal_alpha_unique (m : ℕ) (D u : Fin m → ℝ) (hD : ∀ i, 0 < D i)
    (hpos : ∃ i, 0 < u i) (hneg : ∃ i, u i < 0) :
    (∃! a : ℝ, ∀ b : ℝ,
      ∑ i, D i * Real.exp (-(a * u i)) ≤ ∑ i, D i * Real.exp (-(b * u i))) ∧
    (∀ a : ℝ, (∀ b : ℝ, ∑ i, D i * Real.exp (-(a * u i)) ≤ ∑ i, D i * Real.exp (-(b * u i))) →
      ∑ i, D i * Real.exp (-(a * u i)) / (∑ j, D j * Real.exp (-(a * u j))) * u i = 0) := by sorry

end FoundationsML.MultiClass
