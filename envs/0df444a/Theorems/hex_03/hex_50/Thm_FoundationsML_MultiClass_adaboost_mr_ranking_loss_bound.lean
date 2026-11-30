-- Prove2me | Theorems.hex_03.hex_50.Thm_FoundationsML_MultiClass_adaboost_mr_ranking_loss_bound
-- name    : FoundationsML.MultiClass.adaboost_mr_ranking_loss_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:46:13.952096+00:00
-- url     : https://prove2.me/theorems/035074fa-eb13-5988-94be-61c9da43b2d8
-- title:
--   AdaBoost.MR: training ranking loss $\le\prod_tZ_t$ (Schapire–Singer Theorem 6)
-- statement:
--   This is Theorem 6 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 20–22 (Section 9, Figure 4). It is the training ranking-loss bound for AdaBoost.MR with real-valued weak hypotheses. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MR.
--
--   **Setting.**
--
--   - There are $m\ge1$ training examples $(x_i,Y_i)$. Each label set $Y_i\subseteq\mathcal Y=\{1,\dots,k\}$ is neither empty nor all of $\mathcal Y$.
--   - A pair $(\ell_0,\ell_1)$ is *crucial* for example $i$ if $\ell_0\notin Y_i$ and $\ell_1\in Y_i$.
--   - AdaBoost.MR (Figure 4) starts from
--   $$D_1(i,\ell_0,\ell_1)=\begin{cases}\dfrac1{m\,|Y_i|\,|\mathcal Y-Y_i|}&\text{if }\ell_0\notin Y_i,\ \ell_1\in Y_i,\\[4pt]0&\text{otherwise.}\end{cases}$$
--   - For real-valued weak hypotheses $h_t$ and real weights $\alpha_t$, it updates
--   $$D_{t+1}(i,\ell_0,\ell_1)=\frac{D_t(i,\ell_0,\ell_1)\exp\big(\tfrac12\alpha_t(h_t(x_i,\ell_0)-h_t(x_i,\ell_1))\big)}{Z_t},$$
--   where $Z_t=\sum_{i,\ell_0,\ell_1}D_t(i,\ell_0,\ell_1)\exp\big(\tfrac12\alpha_t(h_t(x_i,\ell_0)-h_t(x_i,\ell_1))\big)$.
--   - The final hypothesis is $f(x,\ell)=\sum_{t=1}^T\alpha_th_t(x,\ell)$.
--
--   **Statement.** The training ranking loss of $f$ is the average fraction of crucial pairs it misorders. It satisfies
--   $$\mathrm{rloss}(f)=\frac1m\sum_{i=1}^m\frac{\big|\{(\ell_0,\ell_1)\in(\mathcal Y-Y_i)\times Y_i:\ f(x_i,\ell_1)\le f(x_i,\ell_0)\}\big|}{|Y_i|\,|\mathcal Y-Y_i|}\le\prod_{t=1}^TZ_t.$$
--
--   As in AdaBoost, this suggests choosing $\alpha_t$ and $h_t$ on each round to minimize $Z_t$. Section 9 of the source develops this, together with the efficient $O(mk)$ implementation of Section 9.1.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 20-22, Section 9, definition of rloss, Figure 4 (AdaBoost.MR), Theorem 6 and its proof. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mr_ranking_loss_bound (m k T : ℕ) (hm : 0 < m) (Y : Fin m → Finset (Fin k))
    (hY : ∀ i, (Y i).Nonempty ∧ (univ \ Y i).Nonempty)
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k → ℝ) (D : ℕ → Fin m → Fin k → Fin k → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i l0 l1, D 0 i l0 l1 = if l0 ∈ univ \ Y i ∧ l1 ∈ Y i then
      1 / ((m : ℝ) * (Y i).card * (univ \ Y i).card) else 0)
    (hZ : ∀ t, Z t = ∑ i, ∑ l0, ∑ l1, D t i l0 l1 *
      Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)))
    (hD : ∀ t i l0 l1, D (t + 1) i l0 l1 = D t i l0 l1 *
      Real.exp (1 / 2 * α t * (h t i l0 - h t i l1)) / Z t) :
    (1 / (m : ℝ)) * ∑ i, (((univ \ Y i) ×ˢ Y i).filter (fun p =>
        ∑ t ∈ range T, α t * h t i p.2 ≤ ∑ t ∈ range T, α t * h t i p.1)).card /
      (((Y i).card : ℝ) * (univ \ Y i).card) ≤ ∏ t ∈ range T, Z t := by sorry

end FoundationsML.MultiClass
