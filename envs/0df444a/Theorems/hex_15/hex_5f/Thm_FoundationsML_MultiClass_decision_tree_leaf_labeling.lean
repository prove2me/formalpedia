-- Prove2me | Theorems.hex_15.hex_5f.Thm_FoundationsML_MultiClass_decision_tree_leaf_labeling
-- name    : FoundationsML.MultiClass.decision_tree_leaf_labeling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:01:25.372489+00:00
-- url     : https://prove2.me/theorems/155f6115-d453-4df5-b528-03b0d0f84d86
-- title:
--   Decision-tree leaves: majority label minimizes errors $=|n|F_{\rm mis}(n)$; mean minimizes squared error
-- statement:
--   This justifies the leaf-labeling rules of decision trees in Section 9.3.3: the majority vote for classification, and the mean of the labels for regression (footnote 14). It also identifies the cost $|n|F(n)$ appearing in (9.15) with the empirical error of a leaf.
--
--   Let $n$ be a leaf receiving $|n|\ge1$ training points, with class labels $y_1,\dots,y_{|n|}\in[k]$, $k\ge1$, and class frequencies $p_l(n)=\frac1{|n|}\,|\{i:y_i=l\}|$. Let $c$ be a majority class, i.e. $|\{i:y_i=c\}|\ge|\{i:y_i=l\}|$ for all $l$. Then:
--
--   1. labeling the leaf with $c$ minimizes the number of misclassified points: $|\{i:y_i\ne c\}|\le|\{i:y_i\ne c'\}|$ for every $c'\in[k]$;
--   2. this minimal number of errors equals $|n|\,F_{\rm mis}(n)$:
--   $$
--   |\{i:y_i\ne c\}|=|n|\Big(1-\max_{l\in[k]}p_l(n)\Big);
--   $$
--   3. for real-valued labels $z_1,\dots,z_{|n|}$, the mean $\bar z=\frac1{|n|}\sum_iz_i$ minimizes the squared error: $\sum_i(z_i-\bar z)^2\le\sum_i(z_i-a)^2$ for all $a\in\mathbb R$.
--
--   **Formalization Note** Leaf points are indexed by `Fin n`, classes by `Fin k`, counts are `Finset.card` of filters, and the maximum is `Finset.sup'`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3 (majority labeling of leaves, Figure 9.2 caption, p. 224; misclassification impurity, p. 226; objective (9.15), p. 227) and footnote 14 (p. 228)

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_leaf_labeling {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (yl : Fin n → Fin k) (c : Fin k)
    (hc : ∀ l, (Finset.univ.filter (fun i => yl i = l)).card ≤
      (Finset.univ.filter (fun i => yl i = c)).card)
    (yr : Fin n → ℝ) :
    (∀ c' : Fin k, (Finset.univ.filter (fun i => yl i ≠ c)).card ≤
      (Finset.univ.filter (fun i => yl i ≠ c')).card) ∧
    ((Finset.univ.filter (fun i => yl i ≠ c)).card : ℝ) =
      n * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun l : Fin k => ((Finset.univ.filter (fun i => yl i = l)).card : ℝ) / n)) ∧
    (∀ a : ℝ, ∑ i, (yr i - (∑ j, yr j) / n) ^ 2 ≤ ∑ i, (yr i - a) ^ 2) := by sorry

end FoundationsML.MultiClass
