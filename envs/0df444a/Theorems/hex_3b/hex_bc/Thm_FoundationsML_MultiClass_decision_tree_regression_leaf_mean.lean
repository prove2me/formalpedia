-- Prove2me | Theorems.hex_3b.hex_bc.Thm_FoundationsML_MultiClass_decision_tree_regression_leaf_mean
-- name    : FoundationsML.MultiClass.decision_tree_regression_leaf_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:16.423219+00:00
-- url     : https://prove2.me/theorems/3bbce902-2342-560d-8f6f-8eb727f91b0b
-- title:
--   Regression trees: the mean label minimizes the squared-error impurity of a leaf
-- statement:
--   This is the regression version of decision-tree learning described in footnote 14 of Mohri, Rostamizadeh and Talwalkar, *Foundations of Machine Learning* (2nd ed., Section 9.3.3, p. 228). There, the label of a leaf is the average of the labels of the points falling in that region, and the impurity is the mean squared error. The lemma shows that the average is the unique label minimizing the squared error at a leaf.
--
--   **Setting.** Let $s$ be a nonempty finite set of training points falling in a leaf, with real labels $y_i$, $i\in s$. Let
--   $$\mu=\frac1{|s|}\sum_{i\in s}y_i$$
--   be their average, and let $c\in\mathbb R$ be any candidate leaf label.
--
--   **Statement.**
--   1. (Bias–variance decomposition)
--   $$\sum_{i\in s}(y_i-c)^2=\sum_{i\in s}(y_i-\mu)^2+|s|\,(c-\mu)^2.$$
--   2. $\sum_{i\in s}(y_i-\mu)^2\le\sum_{i\in s}(y_i-c)^2$.
--   3. Equality in 2 holds only for $c=\mu$.
--
--   Thus labeling each leaf with the mean of its labels minimizes the squared-error impurity, and the resulting impurity of the leaf is $|s|$ times the variance of its labels. This justifies the rule stated in the footnote.
--
--   **Formalization Note.** The leaf's points are a `Finset` of an arbitrary index type.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 9.3.3, p. 228 (PDF p. 245), footnote 14 (regression trees: leaf label = average of labels, impurity = mean squared error)

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_regression_leaf_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ) (c : ℝ) :
    let μ : ℝ := (∑ i ∈ s, y i) / s.card
    ∑ i ∈ s, (y i - c) ^ 2 = ∑ i ∈ s, (y i - μ) ^ 2 + s.card * (c - μ) ^ 2 ∧
      ∑ i ∈ s, (y i - μ) ^ 2 ≤ ∑ i ∈ s, (y i - c) ^ 2 ∧
      (∑ i ∈ s, (y i - c) ^ 2 = ∑ i ∈ s, (y i - μ) ^ 2 → c = μ) := by sorry

end FoundationsML.MultiClass
