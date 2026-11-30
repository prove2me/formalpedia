-- Prove2me | Theorems.hex_47.hex_9c.Thm_FoundationsML_MultiClass_multiclass_svm_weak_duality
-- name    : FoundationsML.MultiClass.multiclass_svm_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:36:48.811721+00:00
-- url     : https://prove2.me/theorems/479c7de5-6e9c-4882-886f-a307dfd05bb7
-- title:
--   Multi-class SVM: weak duality between the primal QP and its kernel dual
-- statement:
--   This is weak duality for the multi-class SVM primal and dual problems of Section 9.3.1.
--
--   Let $\Phi:\mathcal X\to\mathbb H$ be a feature map into a real inner product space with kernel $K(x,x')=\Phi(x)\cdot\Phi(x')$, let $S=((x_1,y_1),\dots,(x_m,y_m))$ with $y_i\in[k]$, and let $C\in\mathbb R$. The primal multi-class SVM problem is
--   $$
--   \min_{W,\xi}\ \frac12\sum_{l=1}^k\|w_l\|^2+C\sum_{i=1}^m\xi_i\quad\text{s.t.}\quad w_{y_i}\cdot\Phi(x_i)\ge w_l\cdot\Phi(x_i)+1-\xi_i\ (l\ne y_i),\quad \xi_i\ge0,
--   $$
--   and its dual is
--   $$
--   \max_{\alpha\in\mathbb R^{m\times k}}\ \sum_{i=1}^m\alpha_i\cdot e_{y_i}-\frac12\sum_{i,j=1}^m(\alpha_i\cdot\alpha_j)K(x_i,x_j)\quad\text{s.t.}\quad 0\le\alpha_{iy_i}\le C,\ \alpha_{ij}\le0\ (j\ne y_i),\ \alpha_i\cdot\mathbf 1=0 .
--   $$
--   For every primal-feasible $(W,\xi)$ and every dual-feasible $\alpha$,
--   $$
--   \sum_{i=1}^m\alpha_{iy_i}-\frac12\sum_{i,j=1}^m(\alpha_i\cdot\alpha_j)K(x_i,x_j)\;\le\;\frac12\sum_{l=1}^k\|w_l\|^2+C\sum_{i=1}^m\xi_i .
--   $$
--
--   Thus every dual-feasible value is a lower bound on the optimal primal value. This is the inequality underlying the primal–dual equivalence stated in the book, which also holds with equality at the optimum by the KKT conditions.
--
--   **Formalization Note** $\alpha_i\cdot e_{y_i}$ is written `a i (y i)`, $\alpha_i\cdot\alpha_j$ is `∑ l, a i l * a j l`, and $K(x_i,x_j)$ is `inner ℝ (Φ (x i)) (Φ (x j))`. The feature space is any real inner product space.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.1, multi-class SVM primal problem (p. 221) and dual problem (p. 222)

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_svm_weak_duality {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0) :
    ∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j)) ≤
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i := by sorry

end FoundationsML.MultiClass
