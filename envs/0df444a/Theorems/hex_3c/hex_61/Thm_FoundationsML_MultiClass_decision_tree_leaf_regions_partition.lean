-- Prove2me | Theorems.hex_3c.hex_61.Thm_FoundationsML_MultiClass_decision_tree_leaf_regions_partition
-- name    : FoundationsML.MultiClass.decision_tree_leaf_regions_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:35.624882+00:00
-- url     : https://prove2.me/theorems/3c616293-20ca-4f24-8c85-7770df7c0ec7
-- title:
--   Leaf regions of a decision tree partition $\mathbb R^N$ into axis-aligned boxes
-- statement:
--   Let $t$ be a binary decision tree over $\mathbb R^N$ whose interior nodes ask numerical questions $X_i\le a$ and whose leaves carry labels in $\mathcal Y$. A point $x$ is routed from the root to a leaf by moving right when the answer is positive and left otherwise. The region of a leaf is the set of points whose traversal ends at that leaf. Then:
--
--   1. every point $x\in\mathbb R^N$ is routed to a leaf of $t$;
--   2. distinct leaves have distinct traversals;
--   3. the regions of distinct leaves are pairwise disjoint;
--   4. the union of the leaf regions is $\mathbb R^N$;
--   5. every leaf region is an axis-aligned box: there are $\ell_i,u_i\in[-\infty,+\infty]$ ($i\in[N]$) such that
--   $$
--   \mathrm{region}=\{x\in\mathbb R^N:\ \ell_i<x_i\le u_i\ \text{for all } i\in[N]\};
--   $$
--   6. the prediction of $t$ is constant on every leaf region.
--
--   This formalizes the statement on p. 225 that "each leaf defines a region of $\mathcal X$ formed by the set of points corresponding exactly to the same node responses ... no two regions intersect and all points belong to exactly one region. Thus, leaf regions define a partition of $\mathcal X$". For numerical questions, the pieces are the axis-aligned rectangles of Figure 9.2, and the tree hypothesis is a piecewise-constant function on this partition.
--
--   **Formalization Note** The tree, traversal, prediction and regions are `ThresholdTree`, `route`, `predict` and `region` from `Def_FoundationsML_MultiClass_ThresholdTree`. Leaves are identified with their traversals in `leafPaths`. Infinite box endpoints are elements of `EReal`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, "Prediction/partitioning", p. 225, and Figure 9.2

import Mathlib
import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree

open FoundationsML.MultiClass.ThresholdTree

namespace FoundationsML.MultiClass

theorem decision_tree_leaf_regions_partition {N : ℕ} {Y : Type} (t : ThresholdTree N Y) :
    (∀ x, t.route x ∈ t.leafPaths) ∧ t.leafPaths.Nodup ∧
    (∀ p ∈ t.leafPaths, ∀ q ∈ t.leafPaths, p ≠ q → Disjoint (t.region p) (t.region q)) ∧
    (⋃ p ∈ t.leafPaths, t.region p) = Set.univ ∧
    (∀ p ∈ t.leafPaths, ∃ lo hi : Fin N → EReal,
      t.region p = {x | ∀ i, lo i < (x i : EReal) ∧ (x i : EReal) ≤ hi i}) ∧
    (∀ p ∈ t.leafPaths, ∀ x ∈ t.region p, ∀ x' ∈ t.region p, t.predict x = t.predict x') := by sorry

end FoundationsML.MultiClass
