-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.TangleTree.result_9_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:19:44.486923+00:00
-- url     : https://prove2.me/submissions/5faafd17-88a7-4192-8a5b-ed5aa58a1c60

import Mathlib
import Definitions.hex_ed.hex_f7.Def_RobertsonSeymour1991_GM10_TangleTree_Hypergraph
import Definitions.hex_ac.hex_78.Def_RobertsonSeymour1991_GM10_TangleTree_TieBreaker

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree.Hypergraph

variable {V E : Type}

lemma sub_eq_iff {G : Hypergraph V E} (A B : G.Sub) :
    A = B ↔ A.verts = B.verts ∧ A.edges = B.edges := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Sub.ext h1 h2

lemma sep_swap {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) : IsSeparation B A := by
  obtain ⟨hu, hi⟩ := h
  rw [sub_eq_iff] at hu
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    exact ⟨by rw [← hu.1]; exact Set.union_comm _ _, by rw [← hu.2]; exact Set.union_comm _ _⟩
  · rw [Set.inter_comm]; exact hi

lemma sep_union_inter {G : Hypergraph V E} {A B C D : G.Sub} (hAB : IsSeparation A B)
    (hCD : IsSeparation C D) : IsSeparation (A.union C) (B.inter D) := by
  obtain ⟨hu, hi⟩ := hAB
  obtain ⟨hu', hi'⟩ := hCD
  rw [sub_eq_iff] at hu hu'
  change A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ at hu
  change C.verts ∪ D.verts = Set.univ ∧ C.edges ∪ D.edges = Set.univ at hu'
  change A.edges ∩ B.edges = ∅ at hi
  change C.edges ∩ D.edges = ∅ at hi'
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    constructor
    · show (A.verts ∪ C.verts) ∪ (B.verts ∩ D.verts) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.verts ∪ B.verts := by rw [hu.1]; trivial
      have h2 : x ∈ C.verts ∪ D.verts := by rw [hu'.1]; trivial
      simp only [Set.mem_union, Set.mem_inter_iff] at h1 h2 ⊢; tauto
    · show (A.edges ∪ C.edges) ∪ (B.edges ∩ D.edges) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.edges ∪ B.edges := by rw [hu.2]; trivial
      have h2 : x ∈ C.edges ∪ D.edges := by rw [hu'.2]; trivial
      simp only [Set.mem_union, Set.mem_inter_iff] at h1 h2 ⊢; tauto
  · show (A.edges ∪ C.edges) ∩ (B.edges ∩ D.edges) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1 | h1, h2, h3⟩
    · have : x ∈ A.edges ∩ B.edges := ⟨h1, h2⟩; rw [hi] at this; exact this
    · have : x ∈ C.edges ∩ D.edges := ⟨h1, h3⟩; rw [hi'] at this; exact this

lemma lam_swap {G : Hypergraph V E} {Λ : Type} [LinearOrder Λ] {lam : G.Sub × G.Sub → Λ}
    (hlam : G.IsTieBreaker lam) {A B : G.Sub} (h : IsSeparation A B) : lam (B, A) = lam (A, B) :=
  (hlam.1 B A A B (sep_swap h) h).2 (Or.inr rfl)

lemma main93 [Finite V] [Finite E] (G : Hypergraph V E)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B C D : G.Sub) (hAB : Hypergraph.IsSeparation A B) (hCD : Hypergraph.IsSeparation C D) :
    lam (A.union C, B.inter D) < lam (A, B) ∨
    lam (A.inter C, B.union D) < lam (C, D) ∨
    (C.le A ∧ B.le D) ∨
    (B = Hypergraph.Sub.top G ∧ C = Hypergraph.Sub.top G ∧ A = D ∧ A.edges = ∅) := by
  rcases hlam.2.1 A B C D hAB hCD with h | h
  swap
  · exact Or.inr (Or.inl h)
  rcases lt_or_eq_of_le h with h | h
  · exact Or.inl h
  have hs := sep_union_inter hAB hCD
  rcases (hlam.1 _ _ _ _ hs hAB).1 h with h' | h'
  · -- (A ∪ C, B ∩ D) = (A, B)
    simp only [Prod.mk.injEq, sub_eq_iff] at h'
    obtain ⟨⟨hv1, he1⟩, ⟨hv2, he2⟩⟩ := h'
    refine Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩))
    · intro x hx; rw [← hv1]; exact Or.inr hx
    · intro x hx; rw [← he1]; exact Or.inr hx
    · intro x hx; rw [← hv2] at hx; exact hx.2
    · intro x hx; rw [← he2] at hx; exact hx.2
  · -- (A ∪ C, B ∩ D) = (B, A)
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    obtain ⟨hu, hi⟩ := hAB
    rw [sub_eq_iff] at hu h1 h2
    change A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ at hu
    change A.verts ∪ C.verts = B.verts ∧ A.edges ∪ C.edges = B.edges at h1
    change B.verts ∩ D.verts = A.verts ∧ B.edges ∩ D.edges = A.edges at h2
    change A.edges ∩ B.edges = ∅ at hi
    have hBv : B.verts = Set.univ := by
      rw [← hu.1, ← h1.1]; ext x; simp only [Set.mem_union]; tauto
    have hBe : B.edges = Set.univ := by
      rw [← hu.2, ← h1.2]; ext x; simp only [Set.mem_union]; tauto
    have hB : B = Sub.top G := (sub_eq_iff _ _).2 ⟨hBv, hBe⟩
    have hAD : A = D := by
      rw [sub_eq_iff]; rw [hBv, Set.univ_inter] at h2; rw [hBe, Set.univ_inter] at h2
      exact ⟨h2.1.symm, h2.2.symm⟩
    have hAe : A.edges = ∅ := by rw [hBe, Set.inter_univ] at hi; exact hi
    subst hAD
    -- apply the second axiom to (C, A) and (A, C)
    have hCA := hCD
    have hAC := sep_swap hCD
    have hsCA : IsSeparation (A.inter C) (Sub.top G) := by
      have := sep_union_inter hAC hCA
      have e1 : A.union C = Sub.top G := hAC.1
      rw [e1] at this
      exact sep_swap (by
        have e2 : C.inter A = A.inter C := by
          rw [sub_eq_iff]; exact ⟨Set.inter_comm _ _, Set.inter_comm _ _⟩
        rw [e2] at this; exact this)
    have hle : lam (A.inter C, Sub.top G) ≤ lam (C, A) := by
      rcases hlam.2.1 C A A C hCA hAC with h3 | h3
      · have e1 : C.union A = Sub.top G := hCA.1
        rw [e1] at h3
        rw [← lam_swap hlam hsCA]; exact h3
      · have e1 : A.inter C = C.inter A := by
          rw [sub_eq_iff]; exact ⟨Set.inter_comm _ _, Set.inter_comm _ _⟩
        have e2 : A.union C = Sub.top G := hAC.1
        rw [e1] at hsCA ⊢; rw [e2] at h3
        rw [lam_swap hlam hCA] at h3
        exact h3.le
    have hBU : B.union A = Sub.top G := by
      rw [hB, sub_eq_iff]; exact ⟨Set.univ_union _, Set.univ_union _⟩
    rcases lt_or_eq_of_le hle with h4 | h4
    · refine Or.inr (Or.inl ?_)
      rw [hBU]; exact h4
    · rcases (hlam.1 _ _ _ _ hsCA hCA).1 h4 with h5 | h5
      · simp only [Prod.mk.injEq] at h5
        obtain ⟨_, h6⟩ := h5
        refine Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_⟩, ?_⟩))
        · rw [← h6]; intro x _; trivial
        · rw [← h6]; intro x _; trivial
        · rw [hB, ← h6]; exact ⟨subset_rfl, subset_rfl⟩
      · simp only [Prod.mk.injEq] at h5
        exact Or.inr (Or.inr (Or.inr ⟨hB, h5.2.symm, rfl, hAe⟩))

end RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B C D : G.Sub) (hAB : Hypergraph.IsSeparation A B) (hCD : Hypergraph.IsSeparation C D) :
    lam (A.union C, B.inter D) < lam (A, B) ∨
    lam (A.inter C, B.union D) < lam (C, D) ∨
    (C.le A ∧ B.le D) ∨
    (B = Hypergraph.Sub.top G ∧ C = Hypergraph.Sub.top G ∧ A = D ∧ A.edges = ∅) :=
  main93 G lam hlam A B C D hAB hCD

#print axioms solution
