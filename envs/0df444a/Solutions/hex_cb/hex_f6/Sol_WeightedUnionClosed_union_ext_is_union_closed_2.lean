-- Prove2me | solution 2 for WeightedUnionClosed.union_ext_is_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:42:09.971631+00:00
-- url     : https://prove2.me/submissions/7625b036-f8a0-4464-aff9-c7573052aa06

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {α : Type} (J : JoinSemilattice α) (A P : α → Prop)
    (hA : IsUnionClosed J A) (hP : IsUnionClosed J P) :
    IsUnionClosed J (UnionExt J A P) := by
  intro x y hx hy
  rcases hx with hAx | hPx | ⟨a1, p1, ha1, hp1, rfl⟩
  · rcases hy with hAy | hPy | ⟨a2, p2, ha2, hp2, rfl⟩
    · exact Or.inl (hA x y hAx hAy)
    · exact Or.inr (Or.inr ⟨x, y, hAx, hPy, rfl⟩)
    · refine Or.inr (Or.inr ⟨J.join x a2, p2, hA x a2 hAx ha2, hp2, ?_⟩)
      exact (J.join_assoc x a2 p2).symm
  · rcases hy with hAy | hPy | ⟨a2, p2, ha2, hp2, rfl⟩
    · exact Or.inr (Or.inr ⟨y, x, hAy, hPx, J.join_comm x y⟩)
    · exact Or.inr (Or.inl (hP x y hPx hPy))
    · refine Or.inr (Or.inr ⟨a2, J.join x p2, ha2, hP x p2 hPx hp2, ?_⟩)
      rw [← J.join_assoc x a2 p2, J.join_comm x a2, J.join_assoc]
  · rcases hy with hAy | hPy | ⟨a2, p2, ha2, hp2, rfl⟩
    · refine Or.inr (Or.inr ⟨J.join a1 y, p1, hA a1 y ha1 hAy, hp1, ?_⟩)
      rw [J.join_assoc a1 p1 y, J.join_comm p1 y, ← J.join_assoc]
    · refine Or.inr (Or.inr ⟨a1, J.join p1 y, ha1, hP p1 y hp1 hPy, ?_⟩)
      exact J.join_assoc a1 p1 y
    · refine Or.inr (Or.inr ⟨J.join a1 a2, J.join p1 p2, hA a1 a2 ha1 ha2, hP p1 p2 hp1 hp2, ?_⟩)
      calc J.join (J.join a1 p1) (J.join a2 p2)
          = J.join a1 (J.join p1 (J.join a2 p2)) := J.join_assoc a1 p1 (J.join a2 p2)
        _ = J.join a1 (J.join (J.join p1 a2) p2) := by rw [← J.join_assoc p1 a2 p2]
        _ = J.join a1 (J.join (J.join a2 p1) p2) := by rw [J.join_comm p1 a2]
        _ = J.join a1 (J.join a2 (J.join p1 p2)) := by rw [J.join_assoc a2 p1 p2]
        _ = J.join (J.join a1 a2) (J.join p1 p2) := (J.join_assoc a1 a2 (J.join p1 p2)).symm
