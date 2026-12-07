-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.TangleTree.result_9_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:23:15.471925+00:00
-- url     : https://prove2.me/submissions/a9003699-3ebb-4279-9628-ca6b34c795c7

import Mathlib
import Definitions.hex_ed.hex_f7.Def_RobertsonSeymour1991_GM10_TangleTree_Hypergraph
import Definitions.hex_ac.hex_78.Def_RobertsonSeymour1991_GM10_TangleTree_TieBreaker
import Definitions.hex_64.hex_c6.Def_RobertsonSeymour1991_GM10_TangleTree_Laminar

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


section Lemmas94
variable {G : Hypergraph V E}

lemma top_of_sep {A B : G.Sub} (h : IsSeparation A B) :
    A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ := by
  have := h.1; rw [sub_eq_iff] at this; exact this

lemma uc (X Y : G.Sub) : X.union Y = Y.union X := by
  rw [sub_eq_iff]; exact ⟨Set.union_comm _ _, Set.union_comm _ _⟩

lemma ic (X Y : G.Sub) : X.inter Y = Y.inter X := by
  rw [sub_eq_iff]; exact ⟨Set.inter_comm _ _, Set.inter_comm _ _⟩

/-- `X ∪ (Y ∩ Z) = X ∪ Z` when `X ∪ Y = G`. -/
lemma u_ic {X Y : G.Sub} (Z : G.Sub) (h : X.verts ∪ Y.verts = Set.univ ∧ X.edges ∪ Y.edges = Set.univ) :
    X.union (Y.inter Z) = X.union Z := by
  rw [sub_eq_iff]
  constructor
  · show X.verts ∪ (Y.verts ∩ Z.verts) = X.verts ∪ Z.verts
    ext x; have : x ∈ X.verts ∪ Y.verts := by rw [h.1]; trivial
    simp only [Set.mem_union, Set.mem_inter_iff] at this ⊢; tauto
  · show X.edges ∪ (Y.edges ∩ Z.edges) = X.edges ∪ Z.edges
    ext x; have : x ∈ X.edges ∪ Y.edges := by rw [h.2]; trivial
    simp only [Set.mem_union, Set.mem_inter_iff] at this ⊢; tauto

/-- `(X ∩ Y) ∪ (X ∩ Z) = X` when `Y ∪ Z = G`. -/
lemma split_sub (X : G.Sub) {Y Z : G.Sub}
    (h : Y.verts ∪ Z.verts = Set.univ ∧ Y.edges ∪ Z.edges = Set.univ) :
    (X.inter Y).union (X.inter Z) = X := by
  rw [sub_eq_iff]
  constructor
  · show (X.verts ∩ Y.verts) ∪ (X.verts ∩ Z.verts) = X.verts
    ext x; have : x ∈ Y.verts ∪ Z.verts := by rw [h.1]; trivial
    simp only [Set.mem_union, Set.mem_inter_iff] at this ⊢; tauto
  · show (X.edges ∩ Y.edges) ∪ (X.edges ∩ Z.edges) = X.edges
    ext x; have : x ∈ Y.edges ∪ Z.edges := by rw [h.2]; trivial
    simp only [Set.mem_union, Set.mem_inter_iff] at this ⊢; tauto

lemma split_disj (X : G.Sub) {Y Z : G.Sub} (h : Y.edges ∩ Z.edges = ∅) :
    (X.inter Y).edges ∩ (X.inter Z).edges = ∅ := by
  show (X.edges ∩ Y.edges) ∩ (X.edges ∩ Z.edges) = ∅
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨_, h1⟩, _, h2⟩
  have : x ∈ Y.edges ∩ Z.edges := ⟨h1, h2⟩
  rw [h] at this; exact this

lemma le_refl' (X : G.Sub) : X.le X := ⟨subset_rfl, subset_rfl⟩

end Lemmas94

set_option maxHeartbeats 4000000 in
lemma order_core {Λ : Type} [LinearOrder Λ] (a c x1 x2 x3 x4 : Λ)
    (R1 : a ≤ x1 ∨ a ≤ x3) (R2 : a ≤ x2 ∨ a ≤ x4) (R3 : c ≤ x2 ∨ c ≤ x3) (R4 : c ≤ x4 ∨ c ≤ x1)
    (T1 : x1 < a ∨ x2 < c) (T1p : x1 < c ∨ x2 < a) (T2 : x3 < a ∨ x4 < c)
    (T2p : x3 < c ∨ x4 < a) : False := by
  rcases T1 with t1 | t1 <;> rcases T1p with t1' | t1' <;>
    rcases T2 with t2 | t2 <;> rcases T2p with t2' | t2' <;>
    rcases R1 with r1 | r1 <;> rcases R2 with r2 | r2 <;> rcases R3 with r3 | r3 <;>
    rcases R4 with r4 | r4 <;> order

lemma main94 [Finite V] [Finite E] (G : Hypergraph V E)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B C D : G.Sub) (hAB : Hypergraph.IsSeparation A B) (hCD : Hypergraph.IsSeparation C D)
    (hrAB : Hypergraph.IsDoublyRobust lam A B) (hrCD : Hypergraph.IsDoublyRobust lam C D) :
    ¬ Hypergraph.Crosses (A, B) (C, D) := by
  intro hcr
  simp only [Crosses] at hcr
  have hBA := sep_swap hAB
  have hDC := sep_swap hCD
  have tAB := top_of_sep hAB
  have tBA := top_of_sep hBA
  have tCD := top_of_sep hCD
  have tDC := top_of_sep hDC
  have s1 := sep_union_inter hAB hCD
  have s3 := sep_union_inter hAB hDC
  have ha' : lam (B, A) = lam (A, B) := lam_swap hlam hAB
  have hc' : lam (D, C) = lam (C, D) := lam_swap hlam hCD
  have w1 : lam (B.inter D, A.union C) = lam (A.union C, B.inter D) := lam_swap hlam s1
  have w3 : lam (B.inter C, A.union D) = lam (A.union D, B.inter C) := lam_swap hlam s3
  -- robustness
  have R1 : lam (A, B) ≤ lam (A.union C, B.inter D) ∨ lam (A, B) ≤ lam (A.union D, B.inter C) := by
    have := hrAB.2 (B.inter D) (B.inter C) (split_sub B tDC) (split_disj B hDC.2)
    rw [ha', u_ic C tAB, u_ic D tAB, w1, w3] at this
    exact this
  have R2 : lam (A, B) ≤ lam (A.inter C, B.union D) ∨ lam (A, B) ≤ lam (A.inter D, B.union C) := by
    have := hrAB.1 (A.inter C) (A.inter D) (split_sub A tCD) (split_disj A hCD.2)
    rw [u_ic D tBA, u_ic C tBA] at this
    exact this
  have R3 : lam (C, D) ≤ lam (A.inter C, B.union D) ∨ lam (C, D) ≤ lam (A.union D, B.inter C) := by
    have := hrCD.1 (C.inter A) (C.inter B) (split_sub C tAB) (split_disj C hAB.2)
    rw [u_ic B tDC, u_ic A tDC, ic C A, uc D B, ic C B, uc D A, w3] at this
    exact this
  have R4 : lam (C, D) ≤ lam (A.inter D, B.union C) ∨ lam (C, D) ≤ lam (A.union C, B.inter D) := by
    have := hrCD.2 (D.inter A) (D.inter B) (split_sub D tAB) (split_disj D hAB.2)
    rw [hc', u_ic B tCD, u_ic A tCD, ic D A, uc C B, ic D B, uc C A, w1] at this
    exact this
  -- (9.3) four times
  have T1 : lam (A.union C, B.inter D) < lam (A, B) ∨ lam (A.inter C, B.union D) < lam (C, D) := by
    rcases main93 G lam hlam A B C D hAB hCD with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))) hcr
    · exfalso; obtain ⟨hB, hC, hAD, _⟩ := h
      apply hcr; right; left
      rw [hAD, hB, hC]; exact ⟨le_refl' _, le_refl' _⟩
  have T1p : lam (A.union C, B.inter D) < lam (C, D) ∨ lam (A.inter C, B.union D) < lam (A, B) := by
    rcases main93 G lam hlam C D A B hCD hAB with h | h | h | h
    · left; rw [uc A C, ic B D]; exact h
    · right; rw [ic A C, uc B D]; exact h
    · exact absurd (Or.inl ⟨h.1, h.2⟩) hcr
    · exfalso; obtain ⟨hD, hA, hCB, _⟩ := h
      apply hcr; right; right; left
      rw [hCB, hD, hA]; exact ⟨le_refl' _, le_refl' _⟩
  have T2 : lam (A.union D, B.inter C) < lam (A, B) ∨ lam (A.inter D, B.union C) < lam (C, D) := by
    rcases main93 G lam hlam A B D C hAB hDC with h | h | h | h
    · exact Or.inl h
    · right; rw [← hc']; exact h
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))) hcr
    · exfalso; obtain ⟨hB, hD, hAC, _⟩ := h
      apply hcr; left
      rw [hAC, hB, hD]; exact ⟨le_refl' _, le_refl' _⟩
  have T2p : lam (A.union D, B.inter C) < lam (C, D) ∨ lam (A.inter D, B.union C) < lam (A, B) := by
    rcases main93 G lam hlam D C A B hDC hAB with h | h | h | h
    · left; rw [← hc', uc A D, ic B C]; exact h
    · right; rw [ic A D, uc B C]; exact h
    · exact absurd (Or.inr (Or.inl ⟨h.1, h.2⟩)) hcr
    · exfalso; obtain ⟨hC, hA, hDB, _⟩ := h
      apply hcr; right; right; right
      rw [hDB, hC, hA]; exact ⟨le_refl' _, le_refl' _⟩
  exact order_core _ _ _ _ _ _ R1 R2 R3 R4 T1 T1p T2 T2p

end RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    {Λ : Type} [LinearOrder Λ] (lam : G.Sub × G.Sub → Λ) (hlam : G.IsTieBreaker lam)
    (A B C D : G.Sub) (hAB : Hypergraph.IsSeparation A B) (hCD : Hypergraph.IsSeparation C D)
    (hrAB : Hypergraph.IsDoublyRobust lam A B) (hrCD : Hypergraph.IsDoublyRobust lam C D) :
    ¬ Hypergraph.Crosses (A, B) (C, D) :=
  main94 G lam hlam A B C D hAB hCD hrAB hrCD

#print axioms solution
