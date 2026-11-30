-- Prove2me | Theorems.hex_1f.hex_69.Thm_FoundationsML_MultiClass_adaboost_mr_efficient_implementation
-- name    : FoundationsML.MultiClass.adaboost_mr_efficient_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:33:58.907612+00:00
-- url     : https://prove2.me/theorems/1f691f49-0ecd-5742-bc86-974d72ca52f3
-- title:
--   Efficient AdaBoost.MR: product-form distributions and $O(mk)$ weights (Schapire–Singer Eqs. (29)–(30))
-- statement:
--   These are the identities behind the efficient implementation of AdaBoost.MR in Section 9.1 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 24–25 (Figure 5, Eqs. (29)–(30)). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MR.
--
--   **Setting.** There are $m$ examples with label sets $Y_i\subseteq\mathcal Y=\{1,\dots,k\}$. Write $Y_i[\ell]=+1$ if $\ell\in Y_i$ and $Y_i[\ell]=-1$ otherwise. AdaBoost.MR (Figure 4) maintains a distribution $D_t(i,\ell_0,\ell_1)$ over crucial pairs $\ell_0\notin Y_i$, $\ell_1\in Y_i$. The efficient version keeps only weights $v_t(i,\ell)$ with the invariant
--   $$D_t(i,\ell_0,\ell_1)=v_t(i,\ell_0)\,v_t(i,\ell_1).\tag{29}$$
--   Let $h(x_i,\ell)$ be the weak hypothesis and $\alpha\in\mathbb R$ the step size.
--
--   **Statement.**
--
--   1. Normalization (Figure 5). Under (29), the normalization factor of Figure 4 factorizes:
--   $$\sum_i\sum_{\ell_0\notin Y_i,\ \ell_1\in Y_i}v(i,\ell_0)v(i,\ell_1)\,e^{\frac12\alpha(h(x_i,\ell_0)-h(x_i,\ell_1))}=\sum_i\Big(\sum_{\ell\notin Y_i}v(i,\ell)e^{\frac12\alpha h(x_i,\ell)}\Big)\Big(\sum_{\ell\in Y_i}v(i,\ell)e^{-\frac12\alpha h(x_i,\ell)}\Big).$$
--   2. Preservation of (29). For $Z>0$, define the updated weights
--   $$v'(i,\ell)=\frac{v(i,\ell)\,e^{-\frac12\alpha Y_i[\ell]h(x_i,\ell)}}{\sqrt Z}.$$
--   Then for every crucial pair,
--   $$\frac{v(i,\ell_0)v(i,\ell_1)\,e^{\frac12\alpha(h(x_i,\ell_0)-h(x_i,\ell_1))}}{Z}=v'(i,\ell_0)\,v'(i,\ell_1).$$
--   So the update of Figure 4 preserves the product form.
--   3. Eq. (30). The weak learner's objective needs only $O(mk)$ weights:
--   $$\frac12\sum_i\sum_{\ell_0\notin Y_i,\ \ell_1\in Y_i}v(i,\ell_0)v(i,\ell_1)\big(h(x_i,\ell_1)-h(x_i,\ell_0)\big)=\sum_{i,\ell}d(i,\ell)\,Y_i[\ell]\,h(x_i,\ell),$$
--   where
--   $$d(i,\ell)=\tfrac12v(i,\ell)\sum_{\ell':\,Y_i[\ell']\ne Y_i[\ell]}v(i,\ell').$$
--
--   Together these reduce the per-round cost of AdaBoost.MR from $\Theta(mk^2)$ to $O(mk)$. They also show that its weak-learning objective has the same form as that of AdaBoost.MH.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 24-25, Section 9.1, Figures 4-5, Eqs. (29)-(30). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MR)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mr_efficient_implementation (m k : ℕ) (Y : Fin m → Finset (Fin k)) (v h : Fin m → Fin k → ℝ) (α : ℝ) :
    (∑ i, ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i,
        v i l0 * v i l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
      ∑ i, (∑ l ∈ univ \ Y i, v i l * Real.exp (1 / 2 * α * h i l)) *
        (∑ l ∈ Y i, v i l * Real.exp (-(1 / 2 * α * h i l)))) ∧
    (∀ Z : ℝ, 0 < Z → ∀ i, ∀ l0 ∉ Y i, ∀ l1 ∈ Y i,
      v i l0 * v i l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) / Z =
        (v i l0 * Real.exp (-(1 / 2 * α * (if l0 ∈ Y i then 1 else -1) * h i l0)) / Real.sqrt Z) *
        (v i l1 * Real.exp (-(1 / 2 * α * (if l1 ∈ Y i then 1 else -1) * h i l1)) / Real.sqrt Z)) ∧
    (1 / 2 * ∑ i, ∑ l0 ∈ univ \ Y i, ∑ l1 ∈ Y i, v i l0 * v i l1 * (h i l1 - h i l0) =
      ∑ i, ∑ l, (1 / 2 * v i l *
          ∑ l' ∈ univ.filter (fun l' => (if l' ∈ Y i then (1:ℝ) else -1) ≠
            (if l ∈ Y i then 1 else -1)), v i l') *
        (if l ∈ Y i then 1 else -1) * h i l) := by sorry

end FoundationsML.MultiClass
