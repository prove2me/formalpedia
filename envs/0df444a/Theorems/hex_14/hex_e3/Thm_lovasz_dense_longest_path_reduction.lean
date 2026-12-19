-- Prove2me | Theorems.hex_14.hex_e3.Thm_lovasz_dense_longest_path_reduction
-- name    : lovasz_dense_longest_path_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:47:15.560175+00:00
-- url     : https://prove2.me/theorems/14e39555-1c05-5bc4-84ad-e19d53d66e55
-- title:
--   Longest-path endpoint-swap reduction for dense Lovasz conjecture
-- statement:
--   Reduces the dense Lovasz conjecture to rotating endpoints of a longest path and growing past any proper support admitting all such endpoint-pairings.

import Mathlib

open SimpleGraph

theorem lovasz_dense_longest_path_reduction
    (rotate : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (l : List V) (a b : V), l.Nodup → l.IsChain G.Adj →
      l.head? = some a → l.getLast? = some b → ¬ G.Adj a b →
      (∀ v, G.Adj a v → v ∈ l) → (∀ v, G.Adj b v → v ∈ l) →
      ∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
        ∀ x ∈ A, ∀ y ∈ B, ∃ p : List V, p.Perm l ∧ p.IsChain G.Adj ∧
          p.head? = some x ∧ p.getLast? = some y)
    (grow : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → (∀ u v : V, ∃ φ : G ≃g G, φ u = v) → ε * Fintype.card V ≤ G.minDegree →
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      (∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
        ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
          ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y ∧ (∀ z ∉ S, ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
            ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain G.Adj ∧
              p.head? = some x ∧ p.getLast? = some y) →
      ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ S.card < q.length) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → (∀ u v : V, ∃ φ : G ≃g G, φ u = v) → ε * Fintype.card V ≤ G.minDegree →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by sorry
