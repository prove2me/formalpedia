-- Prove2me | solution 1 for QThermalClassical.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:48:36.35293+00:00
-- url     : https://prove2.me/submissions/8fe0b87f-5245-4ef9-b97d-e5d41e1e0316

import Mathlib
import Definitions.hex_a6.hex_0d.Def_QThermalClassical_pinStep

set_option autoImplicit false

namespace QT11
open QThermalClassical

lemma phase_star {a : ℂ} (ha : IsPhase a) : IsPhase (star a) := by
  unfold IsPhase at *
  rcases ha with rfl | rfl | rfl | rfl <;> simp [Complex.conj_I]

lemma pauli1_herm (a : Fin 4) : (pauli1 a).conjTranspose = pauli1 a := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
lemma tensorOp_ct (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).conjTranspose = tensorOp (fun q => (M q).conjTranspose) := by
  ext a b
  simp [tensorOp, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [DecidableEq Q] in
lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P).conjTranspose = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_ct]
  simp only [pauli1_herm]

lemma listProd_append (A B : List (PauliWord Q)) :
    listProd (A ++ B) = listProd A * listProd B := by
  simp [listProd, List.map_append, List.prod_append]

lemma listProd_ct (L : List (PauliWord Q)) :
    (listProd L).conjTranspose = listProd L.reverse := by
  induction L with
  | nil => simp [listProd]
  | cons x L ih =>
    have : listProd (x :: L) = pauliOp x * listProd L := by simp [listProd]
    rw [this, Matrix.conjTranspose_mul, ih, pauliOp_herm, List.reverse_cons, listProd_append]
    simp [listProd]

lemma pp_one : IsPauliProd ([] : List (PauliWord Q)) (1 : Op Q) :=
  ⟨1, [], Or.inl rfl, List.Perm.refl _, by simp [listProd]⟩

lemma pp_ct {C : List (PauliWord Q)} {E : Op Q} (h : IsPauliProd C E) :
    IsPauliProd C E.conjTranspose := by
  obtain ⟨ω, L, hω, hL, rfl⟩ := h
  exact ⟨star ω, L.reverse, phase_star hω, (List.reverse_perm L).trans hL,
    by rw [Matrix.conjTranspose_smul, listProd_ct]⟩

lemma herm_new (q : ℝ) (J : Fin 7) (o₁ o₂ : Outcome Q) (W : Monomial Q)
    (hW : IsHermitianMonomial W.op W.terms)
    (h1 : IsPauliProd o₁.C o₁.E) (h2 : IsPauliProd o₂.C o₂.E) :
    IsHermitianMonomial (resetIfZero (pinUpdate q J o₁ o₂ W)).op
      (resetIfZero (pinUpdate q J o₁ o₂ W)).terms := by
  unfold resetIfZero
  split_ifs with hz
  · exact IsHermitianMonomial.base
  clear hz
  fin_cases J <;>
    simp (config := { decide := true }) only [pinUpdate, Fin.isValue, Fin.reduceFinMk, if_false,
      if_true]
  · simpa using hW
  · have h := IsHermitianMonomial.step IsHermitianMonomial.base h1 pp_one
    simpa using h
  · have h := IsHermitianMonomial.step IsHermitianMonomial.base h2 pp_one
    simpa using h
  · have h := IsHermitianMonomial.step hW (pp_ct h1) pp_one
    simpa using h
  · have h := IsHermitianMonomial.step hW (pp_ct h2) pp_one
    simpa using h
  · have h := IsHermitianMonomial.step IsHermitianMonomial.base (pp_ct h1) (pp_ct h2)
    simpa using h
  · have h := IsHermitianMonomial.step hW (pp_ct h1) (pp_ct h2)
    rw [add_comm]
    simpa using h

lemma terms_new (q : ℝ) (J : Fin 7) (o₁ o₂ : Outcome Q) (W : Monomial Q) (x : PauliWord Q)
    (hx : x ∈ (resetIfZero (pinUpdate q J o₁ o₂ W)).terms) :
    x ∈ W.terms ∨ x ∈ o₁.C ∨ x ∈ o₂.C := by
  unfold resetIfZero at hx
  split_ifs at hx with hz
  · simp at hx
  clear hz
  fin_cases J <;>
    simp (config := { decide := true }) only [pinUpdate, Fin.isValue, Fin.reduceFinMk, if_false,
      if_true, List.mem_append] at hx <;> tauto

lemma disj_S {S : Finset Q} {C : List (PauliWord Q)} (h : uSet S C = ∅) :
    Disjoint (wordsSupport C) S := by
  unfold wordsSupport
  rw [Finset.disjoint_biUnion_left]
  intro y hy
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have : y ∈ uSet S C := by
    unfold uSet; rw [Finset.mem_filter]; exact ⟨hy, Finset.nonempty_iff_ne_empty.2 hne⟩
  rw [h] at this; simp at this

lemma uS_sub {S S' : Finset Q} (h : S' ⊆ S) (C : List (PauliWord Q)) :
    uSet S' C ⊆ uSet S C := by
  intro x hx
  unfold uSet at *
  rw [Finset.mem_filter] at *
  obtain ⟨h1, y, hy⟩ := hx
  exact ⟨h1, y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1, h (Finset.mem_inter.1 hy).2⟩⟩

lemma valid_core (c : PauliWord Q → ℝ) (S : Finset Q) (q : ℝ) (J : Fin 7) (o₁ o₂ : Outcome Q)
    (D : Config Q) (W : Monomial Q)
    (hv : IsValidConfig (D ++ [W])) (hDu : ∀ f ∈ D, uSet S f.terms = ∅)
    (hP1 : IsPauliProd o₁.C o₁.E) (hT1 : ∀ b ∈ o₁.C, b ∈ termsIn c S)
    (hP2 : IsPauliProd o₂.C o₂.E) (hT2 : ∀ b ∈ o₂.C, b ∈ termsIn c S) :
    IsValidConfig (D ++ [resetIfZero (pinUpdate q J o₁ o₂ W)]) := by
  obtain ⟨hh, hpw⟩ := hv
  rw [List.pairwise_append] at hpw
  obtain ⟨hpD, -, hDW⟩ := hpw
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact hh f (List.mem_append_left _ hf)
    · exact herm_new q J o₁ o₂ W (hh W (by simp)) hP1 hP2
  · rw [List.pairwise_append]
    refine ⟨hpD, List.pairwise_singleton _ _, ?_⟩
    intro f hf g hg
    rw [List.mem_singleton] at hg
    subst hg
    have hfW := hDW f hf W (by simp)
    have hfS := disj_S (hDu f hf)
    unfold wordsSupport
    rw [Finset.disjoint_biUnion_right]
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases terms_new q J o₁ o₂ W x hx with h | h | h
    · unfold wordsSupport at hfW
      exact ((Finset.disjoint_biUnion_right _ _ _).1 hfW) x (List.mem_toFinset.2 h)
    · have := hT1 x h
      exact hfS.mono_right this.2
    · have := hT2 x h
      exact hfS.mono_right this.2

lemma valid_fresh (D : Config Q) (hv : IsValidConfig D) :
    IsValidConfig (D ++ [(⟨0, 1, []⟩ : Monomial Q)]) := by
  obtain ⟨hh, hpw⟩ := hv
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact hh f hf
    · exact IsHermitianMonomial.base
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro f _ g hg
    rw [List.mem_singleton] at hg
    subst hg
    simp [wordsSupport]

lemma inv_core (S : Finset Q) (a : PauliWord Q) (D : Config Q) (N : Monomial Q)
    (hDu : ∀ f ∈ D, uSet S f.terms = ∅) :
    PinInvariant (S \ pauliSupport a) (D ++ [N]) := by
  unfold PinInvariant
  rw [List.dropLast_concat]
  intro f hf
  exact Finset.subset_empty.1 ((hDu f hf) ▸ uS_sub Finset.sdiff_subset f.terms)

theorem main (c : PauliWord Q → ℝ) (hc0 : c (fun _ => 0) = 0) (q : ℝ) (S : Finset Q)
    (χ : Config Q) :
    ((termsIn c S).Nonempty → ∃ a, IsAdmissible c S χ a) ∧
    ∀ a, IsAdmissible c S χ a → ∀ (o₁ o₂ : Outcome Q) (J : Fin 7),
      (pinStep q S χ a o₁ o₂ J).1 ⊂ S ∧
      (PinInvariant S χ →
        PinInvariant (pinStep q S χ a o₁ o₂ J).1 (pinStep q S χ a o₁ o₂ J).2) ∧
      (IsValidConfig χ → PinInvariant S χ →
        IsPauliProd o₁.C o₁.E → (∀ b ∈ o₁.C, b ∈ termsIn c S) →
        IsPauliProd o₂.C o₂.E → (∀ b ∈ o₂.C, b ∈ termsIn c S) →
        IsValidConfig (pinStep q S χ a o₁ o₂ J).2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    unfold IsAdmissible
    cases χ.getLast? with
    | none => exact ⟨b, hb⟩
    | some e =>
      by_cases hu : (uSet S e.terms).Nonempty
      · obtain ⟨x, hx⟩ := hu
        exact ⟨x, by simp only; rw [if_pos ⟨x, hx⟩]; exact hx⟩
      · exact ⟨b, by simp only; rw [if_neg hu]; exact hb⟩
  intro a ha o₁ o₂ J
  have hS : (pinStep q S χ a o₁ o₂ J).1 = S \ pauliSupport a := rfl
  rw [hS]
  have hterm : a ∈ termsIn c S → S \ pauliSupport a ⊂ S := by
    intro h
    obtain ⟨hca, hsub⟩ := h
    have hne : (pauliSupport a).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      apply hca
      have : a = fun _ => 0 := by
        funext x
        by_contra hx
        have : x ∈ pauliSupport a := by unfold pauliSupport; simp [hx]
        rw [hn] at this; simp at this
      rw [this]; exact hc0
    exact Finset.sdiff_ssubset hsub hne
  have hu_ss : ∀ C : List (PauliWord Q), a ∈ uSet S C → S \ pauliSupport a ⊂ S := by
    intro C h
    unfold uSet at h
    rw [Finset.mem_filter] at h
    obtain ⟨_, x, hx⟩ := h
    rw [Finset.mem_inter] at hx
    exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).2
      ⟨x, hx.2, fun h' => (Finset.mem_sdiff.1 h').2 hx.1⟩
  rcases hl : χ.getLast? with _ | e0
  · rw [List.getLast?_eq_none_iff] at hl
    subst hl
    simp only [IsAdmissible, List.getLast?_nil] at ha
    have hstep : (pinStep q S [] a o₁ o₂ J).2 =
        [] ++ [resetIfZero (pinUpdate q J o₁ o₂ ⟨0, 1, []⟩)] := by
      simp [pinStep]
    rw [hstep]
    refine ⟨hterm ha, fun _ => inv_core S a [] _ (by simp), ?_⟩
    intro _ _ hP1 hT1 hP2 hT2
    exact valid_core c S q J o₁ o₂ [] _ (valid_fresh [] ⟨by simp, by simp⟩) (by simp)
      hP1 hT1 hP2 hT2
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    by_cases hu : (uSet S e0.terms).Nonempty
    · simp only [IsAdmissible, List.getLast?_concat, if_pos hu] at ha
      have hstep : (pinStep q S (ys ++ [e0]) a o₁ o₂ J).2 =
          ys ++ [resetIfZero (pinUpdate q J o₁ o₂ e0)] := by
        simp only [pinStep, List.getLast?_concat, if_pos hu, Option.getD_some,
          List.dropLast_concat]
      rw [hstep]
      have hDu : PinInvariant S (ys ++ [e0]) → ∀ f ∈ ys, uSet S f.terms = ∅ := by
        intro hinv f hf
        exact hinv f (by rw [List.dropLast_concat]; exact hf)
      refine ⟨hu_ss _ ha, fun hinv => inv_core S a ys _ (hDu hinv), ?_⟩
      intro hv hinv hP1 hT1 hP2 hT2
      exact valid_core c S q J o₁ o₂ ys e0 hv (hDu hinv) hP1 hT1 hP2 hT2
    · simp only [IsAdmissible, List.getLast?_concat, if_neg hu] at ha
      have hstep : (pinStep q S (ys ++ [e0]) a o₁ o₂ J).2 =
          (ys ++ [e0]) ++ [resetIfZero (pinUpdate q J o₁ o₂ ⟨0, 1, []⟩)] := by
        simp only [pinStep, List.getLast?_concat, if_neg hu, Option.getD_some,
          List.dropLast_concat]
      rw [hstep]
      have hDu : PinInvariant S (ys ++ [e0]) → ∀ f ∈ ys ++ [e0], uSet S f.terms = ∅ := by
        intro hinv f hf
        rw [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hinv f (by rw [List.dropLast_concat]; exact hf)
        · exact Finset.not_nonempty_iff_eq_empty.1 hu
      refine ⟨hterm ha, fun hinv => inv_core S a _ _ (hDu hinv), ?_⟩
      intro hv hinv hP1 hT1 hP2 hT2
      exact valid_core c S q J o₁ o₂ _ _ (valid_fresh _ hv) (hDu hinv) hP1 hT1 hP2 hT2

end QT11

open QThermalClassical in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (c : PauliWord Q → ℝ)
    (hc0 : c (fun _ => 0) = 0) (q : ℝ) (S : Finset Q) (χ : Config Q) :
    ((termsIn c S).Nonempty → ∃ a, IsAdmissible c S χ a) ∧
    ∀ a, IsAdmissible c S χ a → ∀ (o₁ o₂ : Outcome Q) (J : Fin 7),
      (pinStep q S χ a o₁ o₂ J).1 ⊂ S ∧
      (PinInvariant S χ →
        PinInvariant (pinStep q S χ a o₁ o₂ J).1 (pinStep q S χ a o₁ o₂ J).2) ∧
      (IsValidConfig χ → PinInvariant S χ →
        IsPauliProd o₁.C o₁.E → (∀ b ∈ o₁.C, b ∈ termsIn c S) →
        IsPauliProd o₂.C o₂.E → (∀ b ∈ o₂.C, b ∈ termsIn c S) →
        IsValidConfig (pinStep q S χ a o₁ o₂ J).2) :=
  QT11.main c hc0 q S χ

#print axioms solution
