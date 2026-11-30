-- Prove2me | Theorems.hex_18.hex_d6.Thm_FoundationsML_MultiClass_adaboost_mr_multiclass_training_error_bound
-- name    : FoundationsML.MultiClass.adaboost_mr_multiclass_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:32:45.785718+00:00
-- url     : https://prove2.me/theorems/18d6349a-dfbf-46e1-aaab-050a81db5547
-- title:
--   AdaBoost.MR multi-class training error $\le k\exp(-2\sum_t((\epsilon_t^+-\epsilon_t^-)/2)^2)$
-- statement:
--   This is the multi-class training-error guarantee for AdaBoost.MR (Exercise 9.4), obtained from its pairwise (ranking) error bound.
--
--   Under the hypotheses of `FoundationsML.MultiClass.adaboost_mr_pairwise_error_bound`, let $f_T$ be the score function returned by AdaBoost.MR after $T$ rounds on a sample of $m\ge1$ points with $k+1\ge2$ classes. Base hypotheses take values in $\{\pm1\}$, and $\epsilon_t^\pm>0$. Then the fraction of training points on which the true label is not the unique maximizer of $f_T(x_i,\cdot)$ satisfies
--   $$
--   \frac1m\sum_{i=1}^m\mathbf 1\big[\exists\,l\ne y_i:\ f_T(x_i,y_i)\le f_T(x_i,l)\big]\;\le\;k\exp\Big(-2\sum_{t=1}^T\Big(\frac{\epsilon_t^+-\epsilon_t^-}2\Big)^2\Big).
--   $$
--
--   Equivalently, the empirical error of $x\mapsto\operatorname{argmax}_lf_T(x,l)$, with ties counted as errors, i.e. the fraction of points with $\rho_{f_T}(x_i,y_i)\le0$, decreases exponentially in the squared edges of the base hypotheses.
--
--   **Formalization Note** AdaBoost.MR is defined in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMR`, with classes `Fin (k+1)`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.4(c),(e), p. 238, with Theorem 10.3, p. 247

import Mathlib
import Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR

namespace FoundationsML.MultiClass

theorem adaboost_mr_multiclass_training_error_bound {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    (1 / (m : ℝ)) * ∑ i, (if ∃ l, l ≠ y i ∧
        MREnsemble S y h T (S i, y i) ≤ MREnsemble S y h T (S i, l) then (1 : ℝ) else 0) ≤
      k * Real.exp (-2 * ∑ t ∈ Finset.range T,
        ((MREpsPlus S y h t - MREpsMinus S y h t) / 2) ^ 2) := by sorry

end FoundationsML.MultiClass
