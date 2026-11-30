-- Prove2me | Theorems.hex_33.hex_53.Thm_FoundationsML_MultiClass_adaboost_mh_binary_alpha_and_oblivious
-- name    : FoundationsML.MultiClass.adaboost_mh_binary_alpha_and_oblivious
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:52:42.057273+00:00
-- url     : https://prove2.me/theorems/3353001e-b426-547f-8cd1-abf3d7c9f395
-- title:
--   AdaBoost.MH with $\pm1$ hypotheses: $Z=\sqrt{1-r^2}$, Hamming loss $(1-r)/2$, optimal oblivious $h$ (Schapire–Singer Eqs. (12)–(14))
-- statement:
--   This collects the analysis of AdaBoost.MH with $\{-1,+1\}$-valued weak hypotheses in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 15, Section 7, Eqs. (12)–(14) and the Example on oblivious weak hypotheses. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.**
--
--   - There are $m$ examples with label sets $Y_i\subseteq\{1,\dots,k\}$. Write $Y_i[\ell]=+1$ if $\ell\in Y_i$ and $-1$ otherwise.
--   - $D(i,\ell)$ are weights summing to $1$ (the current AdaBoost.MH distribution).
--   - The weak hypothesis takes values $h(x_i,\ell)\in\{-1,+1\}$, and
--   $$r=\sum_{i,\ell}D(i,\ell)\,Y_i[\ell]\,h(x_i,\ell)\tag{14}$$
--   is its correlation. Assume $-1<r<1$.
--
--   **Statement.**
--
--   1. With $\alpha=\tfrac12\ln\frac{1+r}{1-r}$ (Eq. (13)), the normalization factor (12) equals
--   $$Z=\sum_{i,\ell}D(i,\ell)\exp\big(-\alpha\,Y_i[\ell]\,h(x_i,\ell)\big)=\sqrt{1-r^2}.$$
--   2. $(1-r)/2$ is the weighted Hamming loss of $h$:
--   $$\frac{1-r}2=\sum_{i,\ell}D(i,\ell)\,[\![h(x_i,\ell)\ne Y_i[\ell]]\!].$$
--   3. (Oblivious hypotheses.) Among weak hypotheses $g(\ell)\in\{-1,+1\}$ that ignore the instance, the correlation $\sum_{i,\ell}D(i,\ell)Y_i[\ell]g(\ell)$ is maximized by
--   $$g(\ell)=\operatorname{sign}\Big(\sum_iD(i,\ell)\,Y_i[\ell]\Big),$$
--   with $\operatorname{sign}(0)=+1$.
--
--   Hence the weak learner's goal on each round is to maximize $|r|$. For oblivious hypotheses this is solved in closed form, label by label.
--
--   **Formalization Note.** Part 1 does not require the weights to be nonnegative: only $\sum D=1$ and $-1<r<1$ are used.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 15, Section 7, Eqs. (12)-(14), the note on (1-r_t)/2, and the Example (oblivious weak hypotheses). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mh_binary_alpha_and_oblivious (m k : ℕ) (Y : Fin m → Finset (Fin k)) (D : Fin m → Fin k → ℝ)
    (hsum : ∑ i, ∑ l, D i l = 1) (h : Fin m → Fin k → ℝ) (hh : ∀ i l, h i l = 1 ∨ h i l = -1)
    (r : ℝ) (hr : r = ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) * h i l)
    (hr1 : -1 < r) (hr2 : r < 1) :
    ∑ i, ∑ l, D i l * Real.exp (-(1 / 2 * Real.log ((1 + r) / (1 - r)) *
        (if l ∈ Y i then 1 else -1) * h i l)) = Real.sqrt (1 - r ^ 2) ∧
    (1 - r) / 2 = ∑ i, ∑ l, (if h i l ≠ (if l ∈ Y i then 1 else -1) then D i l else 0) ∧
    ∀ g : Fin k → ℝ, (∀ l, g l = 1 ∨ g l = -1) →
      ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) * g l ≤
        ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) *
          (if 0 ≤ ∑ j, D j l * (if l ∈ Y j then 1 else -1) then 1 else -1) := by sorry

end FoundationsML.MultiClass
