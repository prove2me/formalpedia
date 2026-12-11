-- Prove2me | solution 1 for WeightedUnionClosed.union_ext_is_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:14.340668+00:00
-- url     : https://prove2.me/submissions/a64bb698-3904-4cd5-bea2-be50dce25c11

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {α : Type} (J : JoinSemilattice α) (A P : α → Prop)
    (hA : IsUnionClosed J A) (hP : IsUnionClosed J P) :
    IsUnionClosed J (UnionExt J A P) := by
  have as := J.join_assoc
  have cm := J.join_comm
  intro x y hx hy
  rcases hx with hx | hx | ⟨a, p, ha, hp, rfl⟩ <;> rcases hy with hy | hy | ⟨a2, p2, ha2, hp2, rfl⟩
  · exact Or.inl (hA _ _ hx hy)
  · exact Or.inr (Or.inr ⟨x, y, hx, hy, rfl⟩)
  · exact Or.inr (Or.inr ⟨J.join x a2, p2, hA _ _ hx ha2, hp2, (as _ _ _).symm⟩)
  · exact Or.inr (Or.inr ⟨y, x, hy, hx, cm _ _⟩)
  · exact Or.inr (Or.inl (hP _ _ hx hy))
  · refine Or.inr (Or.inr ⟨a2, J.join x p2, ha2, hP _ _ hx hp2, ?_⟩)
    rw [← as, cm x a2, as]
  · refine Or.inr (Or.inr ⟨J.join a y, p, hA _ _ ha hy, hp, ?_⟩)
    rw [as, cm p y, ← as]
  · exact Or.inr (Or.inr ⟨a, J.join p y, ha, hP _ _ hp hy, as _ _ _⟩)
  · refine Or.inr (Or.inr ⟨J.join a a2, J.join p p2, hA _ _ ha ha2, hP _ _ hp hp2, ?_⟩)
    rw [as, ← as p, cm p a2, as a2, ← as a]
