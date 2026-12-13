-- Prove2me | solution 1 for WilliamsonShmoys.sequence_from_edge_enumeration__p2m_5afb1874_83c6_4429_86a3_ce5c27512c9e_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T23:12:39.15703+00:00
-- url     : https://prove2.me/submissions/2b9516e1-e797-4835-af61-8d08980eac71

import Mathlib

set_option autoImplicit false

open SimpleGraph

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (M H : SimpleGraph V)
    (hMH : M ≤ H)
    (hconn : H.Connected)
    (hbridge : ∀ u v : V, H.Adj u v → ¬ M.Adj u v →
      ¬ (H.deleteEdges {s(u, v)}).Reachable u v)
    {n : Nat} (e : Fin n → V × V)
    (hcanon : ∀ i, (e i).1 < (e i).2)
    (hedge : ∀ i, H.Adj (e i).1 (e i).2 ∧ ¬ M.Adj (e i).1 (e i).2)
    (hdistinct : ∀ i j, i ≠ j → e i ≠ e j)
    (hcover : ∀ u v, H.Adj u v → M.Adj u v ∨
      ∃ i, ((u = (e i).1 ∧ v = (e i).2) ∨ (u = (e i).2 ∧ v = (e i).1))) :
    ∃ (f : Fin (n + 1) → SimpleGraph V),
      f 0 = M ∧
      (∀ x y : V, (f (Fin.last n)).Reachable x y) ∧
      (∀ i : Fin n, ∃ x y : V,
        ¬ (f i.castSucc).Reachable x y ∧
        ∀ u v : V,
          (f i.succ).Adj u v ↔
            (f i.castSucc).Adj u v ∨
              ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) := by
  have key : ∀ i j : Fin n, s((e i).1, (e i).2) = s((e j).1, (e j).2) → i = j := by
    intro i j h
    by_contra hne
    apply hdistinct i j hne
    have hi := hcanon i
    have hj := hcanon j
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hi; have := hj
      rw [h1] at hi; rw [h2] at hi
      exact absurd hi (not_lt.2 (le_of_lt hj))
  let f : Fin (n + 1) → SimpleGraph V := fun k =>
    M ⊔ SimpleGraph.fromEdgeSet {s | ∃ j : Fin n, j.val < k.val ∧ s = s((e j).1, (e j).2)}
  have fadj : ∀ (k : Fin (n+1)) (a b : V), (f k).Adj a b ↔ M.Adj a b ∨
      ∃ j : Fin n, j.val < k.val ∧ s(a, b) = s((e j).1, (e j).2) := by
    intro k a b
    simp only [f, sup_adj, fromEdgeSet_adj, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨⟨j, hj, hs⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hs⟩
    · rintro (h | ⟨j, hj, hs⟩)
      · exact Or.inl h
      · refine Or.inr ⟨⟨j, hj, hs⟩, ?_⟩
        intro hab
        subst hab
        have := hcanon j
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1.symm.trans h2) (ne_of_lt this)
        · exact absurd (h2.symm.trans h1) (ne_of_lt this)
  refine ⟨f, ?_, ?_, ?_⟩
  · ext a b
    rw [fadj]
    simp
  · intro x y
    have hle : H ≤ f (Fin.last n) := by
      intro a b hab
      rw [fadj]
      rcases hcover a b hab with h | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl h
      · refine Or.inr ⟨i, by simp, ?_⟩
        rw [h1, h2]
      · refine Or.inr ⟨i, by simp, ?_⟩
        rw [h1, h2, Sym2.eq_swap]
    exact (hconn.preconnected x y).mono hle
  · intro i
    refine ⟨(e i).1, (e i).2, ?_, ?_⟩
    · intro hr
      apply hbridge _ _ (hedge i).1 (hedge i).2
      refine hr.mono ?_
      intro a b hab
      rw [fadj] at hab
      rw [deleteEdges_adj]
      simp only [Fin.coe_castSucc] at hab
      rcases hab with h | ⟨j, hj, hs⟩
      · refine ⟨hMH h, ?_⟩
        intro hs
        rw [Set.mem_singleton_iff] at hs
        apply (hedge i).2
        rw [← SimpleGraph.mem_edgeSet, ← hs, SimpleGraph.mem_edgeSet]
        exact h
      · have hjne : j ≠ i := by
          intro h; subst h; exact lt_irrefl _ hj
        have hH : H.Adj a b := by
          have := (hedge j).1
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact this
          · rw [h1, h2]; exact this.symm
        refine ⟨hH, ?_⟩
        intro hs'
        rw [Set.mem_singleton_iff] at hs'
        rw [hs'] at hs
        exact hjne (key j i hs.symm)
    · intro u v
      rw [fadj, fadj]
      simp only [Fin.coe_castSucc, Fin.val_succ]
      constructor
      · rintro (h | ⟨j, hj, hs⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact Or.inl (Or.inr ⟨j, hj, hs⟩)
          · have : j = i := Fin.ext hj
            subst this
            rw [Sym2.eq_iff] at hs
            exact Or.inr hs
      · rintro ((h | ⟨j, hj, hs⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hs⟩
        · exact Or.inr ⟨i, Nat.lt_succ_self _, by rw [h1, h2]⟩
        · exact Or.inr ⟨i, Nat.lt_succ_self _, by rw [h1, h2, Sym2.eq_swap]⟩
