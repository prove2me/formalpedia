-- Prove2me | Theorems.hex_28.hex_99.Thm_FoundationsML_MultiClass_multiway_tree_growth_leaf_internal_weight_invariant
-- name    : FoundationsML.MultiClass.multiway_tree_growth_leaf_internal_weight_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:10.66947+00:00
-- url     : https://prove2.me/theorems/2899f450-908a-57b9-8e96-cdea579a81d1
-- title:
--   Best-first tree growth keeps every leaf weight below every internal-node weight (Mansour–McAllester, invariant in the proof of Lemma 5.4)
-- statement:
--   This is the invariant stated at the start of the proof of Lemma 5.4 in Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999).
--
--   Consider a tree-growth process on weighted trees. It starts from a single leaf of weight $w_0\ge0$. At each step it selects a leaf of **maximal** weight $w$, makes it an internal node, and gives it children with nonnegative weights summing to at most $w$. Record the state as the pair (multiset of leaf weights, multiset of internal-node weights).
--
--   **Lemma.** Throughout the process,
--   $$
--   \max_{\ell\ \text{leaf}}w_\ell\le\min_{m\ \text{internal}}w_m .
--   $$
--
--   In the multi-branch procedure the weight of node $m$ in $\mathrm{VW}(T)$ is $w_m=p_mI(q_m)$. The procedure always expands a leaf maximizing this weight, and for a $\gamma$-boosting run the children's weights sum to at most $e(k)w_m\le w_m$ (Lemma 5.3). So the lemma applies. Combined with the bound for leaves after an acceptable multi-way expansion (`multiway_tree_growth_global_safety_bound`), it yields the global-safety condition of Lemma 5.4.
--
--   **Formalization Note** Runs are reflexive–transitive closures of the one-step relation. The children's weights are only required to sum to at most the parent's weight, which covers the factor $e(k)\le1$ of the source.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 5, proof of Lemma 5.4, first invariant max_{l in L(VW(T))} w_l <= min_{m in N(VW(T))} w_m, pp. 305-306

import Mathlib

namespace FoundationsML.MultiClass

theorem multiway_tree_growth_leaf_internal_weight_invariant (w₀ : ℝ) (hw₀ : 0 ≤ w₀) :
    -- a state is `(leaf weights, internal node weights)`; one step expands a leaf of maximal
    -- weight `w` into children with nonnegative weights summing to at most `w`
    let step : Multiset ℝ × Multiset ℝ → Multiset ℝ × Multiset ℝ → Prop := fun S S' =>
      ∃ w L, S.1 = w ::ₘ L ∧ (∀ x ∈ S.1, x ≤ w) ∧
        ∃ cs : Multiset ℝ, (∀ x ∈ cs, 0 ≤ x) ∧ cs.sum ≤ w ∧ S' = (L + cs, w ::ₘ S.2)
    ∀ S, Relation.ReflTransGen step ({w₀}, 0) S → ∀ l ∈ S.1, ∀ m ∈ S.2, l ≤ m := by sorry

end FoundationsML.MultiClass
