-- Prove2me | Theorems.hex_20.hex_f9.Thm_pebbling_tree_product_reduction
-- name    : pebbling_tree_product_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:53:57.432798+00:00
-- url     : https://prove2.me/theorems/20f9f481-3a70-5a25-9aef-27dcd5c78577
-- title:
--   Tree-product regime split for Graham pebbling conjecture
-- statement:
--   Splits Graham's pebbling number conjecture into the tree-by-tree case (Moews) and pairs with at least one non-tree factor.

import Mathlib

theorem pebbling_tree_product_reduction
    (treeCase : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected → G.IsTree → H.IsTree →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t })
    (remaining : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected → ¬ (G.IsTree ∧ H.IsTree) →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t }) :
    ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } := by sorry
