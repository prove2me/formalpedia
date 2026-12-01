-- Prove2me | Theorems.hex_11.hex_9f.Thm_ThomasseCharbit_weightedDegree_substitution
-- name    : ThomasseCharbit.weightedDegree_substitution
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-01T06:06:33.388002+00:00
-- url     : https://prove2.me/theorems/119f058d-3c72-5127-be8d-e2e14d107760
-- title:
--   The self-weighted indegree bound is preserved by substitution of finite digraphs
-- statement:
--   For a finite digraph $G$ and a real number $s$, consider the following property. For every assignment of nonnegative weights $w$ to its vertices, some vertex $x$ satisfies $s\sum_{y\to x}w(y)+w(x)\le\sum_y w(y)$. Let a finite loopless outer digraph and every one of its finite inner digraphs have this property for the same $s$. Replace each outer vertex by its inner digraph, retain all inner arcs, and put an arc between any two vertices in different blocks exactly when the corresponding outer arc exists. The resulting digraph satisfies the same inequality for every assignment of nonnegative vertex weights. The statement includes assignments giving zero total weight to a block. At $s=3$, uniform weights give a vertex of indegree strictly below one third of the enlarged field.
-- source:
--   Thomassé–Charbit proof notes, “A finite weighted test for prime majority digraphs”, section “The equivalence”, paragraph “Substitution”, and TCWeightedSubstitution.closed, November 2026. The formalization expresses the graph substitution directly on disjoint vertex blocks. The general four-order question is discussed in Pierre Charbit’s thesis, §5.3, printed p.70, https://www.irif.fr/~charbit/Recherche/publis/these_en.pdf#page=74.

import Mathlib

theorem ThomasseCharbit.weightedDegree_substitution {I : Type} {W : I → Type} [Fintype I] [∀ i, Fintype (W i)] [DecidableEq I]
    (s : ℝ) (outer : I → I → Bool) (loopless : ∀ i, outer i i = false)
    (inner : ∀ i, W i → W i → Bool) :
    let bound (X : Type) [Fintype X] (arc : X → X → Bool) : Prop :=
      ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∃ x,
        s * (∑ y, if arc y x then w y else 0) + w x ≤ ∑ y, w y
    let expanded (u v : Σ i, W i) : Bool :=
      if h : u.1 = v.1 then inner v.1 (cast (congrArg W h) u.2) v.2 else outer u.1 v.1
    bound I outer → (∀ i, bound (W i) (inner i)) → bound (Σ i, W i) expanded := by sorry
