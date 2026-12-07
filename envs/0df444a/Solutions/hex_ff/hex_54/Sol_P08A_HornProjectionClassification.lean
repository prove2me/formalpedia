-- Prove2me | solution 1 for P08A_HornProjectionClassification
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T16:26:45.229992+00:00
-- url     : https://prove2.me/submissions/9bfe01fa-f194-4844-af9b-8bb941a868eb

import Definitions.hex_f9.hex_4d.Def_P08A_HornProjectionClassifier
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.BooleanAlgebra.Defs

set_option autoImplicit false

open Classical

namespace P08A

theorem wordMeet_eq_inf {n : Nat} (x y : Fin n → Bool) :
    WordMeet x y = x ⊓ y := by
  funext i
  cases x i <;> cases y i <;> rfl

theorem wordLE_iff_le {n : Nat} (x y : Fin n → Bool) :
    WordLE x y ↔ x ≤ y := by
  change (∀ i, x i = true → y i = true) ↔ ∀ i, x i ≤ y i
  simp [Bool.le_iff_imp]

theorem meet_preserving_classification {n : Nat}
    (f : (Fin n → Bool) → Bool)
    (hm : ∀ x y, f (WordMeet x y) = (f x && f y)) :
    CoordinateShape f := by
  by_cases hempty : ∀ x, f x = false
  · exact Or.inl hempty
  · let s : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = true
    have hs : s.Nonempty := by
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ false := by simpa [not_forall] using hempty
      have hxt : f x = true := by cases h : f x <;> simp_all
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxt⟩⟩
    let a : Fin n → Bool := s.inf id
    have ha_or : a = WordTop ∨ f a = true := by
      change s.inf id = WordTop ∨ f (s.inf id) = true
      refine Finset.inf_induction (s := s) (f := id)
        (p := fun z : Fin n → Bool => z = WordTop ∨ f z = true) ?_ ?_ ?_
      · exact Or.inl rfl
      · intro u hu v hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact Or.inl (by simp [hu, hv])
        · apply Or.inr
          have htopmeet : WordTop ⊓ v = v := by
            funext i
            simp [WordTop]
          simpa [hu, htopmeet] using hv
        · apply Or.inr
          have hmeetop : u ⊓ WordTop = u := by
            funext i
            simp [WordTop]
          simpa [hv, hmeetop] using hu
        · apply Or.inr
          have h := hm u v
          rw [wordMeet_eq_inf] at h
          simpa [hu, hv] using h.symm
      · intro x hx
        exact Or.inr (Finset.mem_filter.mp hx).2
    have htop : f WordTop = true := by
      obtain ⟨x, hx⟩ := hs
      have hxmem := Finset.mem_filter.mp hx
      have hmeet : WordMeet x WordTop = x := by
        funext i
        cases hx : x i <;> simp [WordMeet, WordTop, hx]
      have h := hm x WordTop
      rw [hmeet, hxmem.2] at h
      cases hf : f WordTop with
      | false => simp [hf] at h
      | true => rfl
    have hmin : f a = true := by
      rcases ha_or with haTop | htrue
      · rw [haTop]
        exact htop
      · exact htrue
    have hleast : ∀ x, f x = true → WordLE a x := by
      intro x hx
      apply (wordLE_iff_le a x).mpr
      dsimp [a]
      exact Finset.inf_le (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    have hchar : ∀ x, f x = true ↔ WordLE a x := by
      intro x
      constructor
      · exact hleast x
      · intro hx
        have hmeet : WordMeet a x = a := by
          funext i
          by_cases ha : a i = true
          · have hxi := hx i ha
            simp [WordMeet, ha, hxi]
          · simp [WordMeet, ha]
        have h := hm a x
        rw [hmeet, hmin] at h
        simpa using h.symm
    let t : Finset (Fin n) := Finset.univ.filter fun i => a i = true
    have hcond (x : Fin n → Bool) :
        (∀ i ∈ t, x i = true) ↔ WordLE a x := by
      constructor
      · intro hx i hi
        have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact hx i hit
      · intro hx i hi
        exact hx i (Finset.mem_filter.mp hi).2
    refine Or.inr ⟨t, ?_⟩
    intro x
    by_cases hc : ∀ i ∈ t, x i = true
    · have ht : f x = true := (hchar x).mpr ((hcond x).mp hc)
      change f x = (if ∀ i ∈ t, x i = true then true else false)
      rw [if_pos hc]
      exact ht
    · have hf : f x ≠ true := by
        intro ht
        exact hc ((hcond x).mpr ((hchar x).mp ht))
      change f x = (if ∀ i ∈ t, x i = true then true else false)
      rw [if_neg hc]
      cases hfx : f x
      · rfl
      · exact False.elim (hf hfx)

theorem clause_meet_closed {α : Type} (c : HClause α) (ρ σ : α → Bool)
    (hρ : ClauseSat c ρ) (hσ : ClauseSat c σ) :
    ClauseSat c (PointMeet ρ σ) := by
  intro hp
  have hpρ : ∀ v ∈ c.premises, ρ v = true := by
    intro v hv
    have h := hp v hv
    simp [PointMeet] at h
    exact h.1
  have hpσ : ∀ v ∈ c.premises, σ v = true := by
    intro v hv
    have h := hp v hv
    simp [PointMeet] at h
    exact h.2
  cases hc : c.conclusion with
  | none =>
    have hfalse : False := by simpa [hc] using hρ hpρ
    exact hfalse
  | some v =>
    have hρv : ρ v = true := by simpa [hc] using hρ hpρ
    have hσv : σ v = true := by simpa [hc] using hσ hpσ
    simp [PointMeet, hρv, hσv]

theorem cnf_meet_closed {α : Type} (cs : Set (HClause α))
    (ρ σ : α → Bool) (hρ : CNFSat cs ρ) (hσ : CNFSat cs σ) :
    CNFSat cs (PointMeet ρ σ) := by
  intro c hc
  exact clause_meet_closed c ρ σ (hρ c hc) (hσ c hc)

theorem assignment_meet {n m k : Nat}
    (x x' : Fin n → Bool) (y y' : Fin m → Bool) (z z' : Fin k → Bool) :
    PointMeet (Assign x y z) (Assign x' y' z') =
      Assign (WordMeet x x') (WordMeet y y') (WordMeet z z') := by
  funext v
  cases v with
  | inl i => rfl
  | inr v =>
    cases v with
    | inl j => rfl
    | inr a => rfl

theorem horn_projection_meet_preserving {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool))
    (henc : HornGraphRepresentable f) :
    ∀ x x', f (WordMeet x x') = WordMeet (f x) (f x') := by
  obtain ⟨k, cs, hsem⟩ := henc
  intro x x'
  obtain ⟨z, hz⟩ := (hsem x (f x)).mp rfl
  obtain ⟨z', hz'⟩ := (hsem x' (f x')).mp rfl
  have hclosed := cnf_meet_closed cs (Assign x (f x) z) (Assign x' (f x') z') hz hz'
  have hmodel := (hsem (WordMeet x x') (WordMeet (f x) (f x'))).mpr
    ⟨WordMeet z z', by simpa [assignment_meet] using hclosed⟩
  exact hmodel

theorem coordinate_shape_spec {n : Nat} (f : (Fin n → Bool) → Bool)
    (h : CoordinateShape f) :
    ∃ s : Option (Finset (Fin n)), ∀ x, f x = SpecValue s x := by
  rcases h with hfalse | ⟨t, ht⟩
  · exact ⟨none, by simpa [SpecValue] using hfalse⟩
  · exact ⟨some t, by simpa [SpecValue] using ht⟩

theorem meet_preserving_vector_shape {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool))
    (hm : ∀ x x', f (WordMeet x x') = WordMeet (f x) (f x')) :
    VectorShape f := by
  classical
  let hshape := fun j : Fin m =>
    coordinate_shape_spec (fun x => f x j)
      (meet_preserving_classification (fun x => f x j)
        (fun x x' => congrFun (hm x x') j))
  let spec : Fin m → Option (Finset (Fin n)) := fun j => Classical.choose (hshape j)
  refine ⟨spec, ?_⟩
  intro x j
  exact (Classical.choose_spec (hshape j)) x

theorem spec_cnf_iff {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n)))
    (x : Fin n → Bool) (y : Fin m → Bool) :
    CNFSat (SpecClauseSet spec) (Assign x y (@ZeroAux n m)) ↔
      ∀ j, y j = SpecValue (spec j) x := by
  constructor
  · intro h j
    cases hs : spec j with
    | none =>
      let c : HClause (GraphVar n m 0) := ⟨{OutputVar j}, none⟩
      have hc : c ∈ SpecClauseSet spec := ⟨j, by simp [c, hs]⟩
      have hcl := h c hc
      by_cases hy : y j = true
      · have hp : ∀ v ∈ c.premises, Assign x y (@ZeroAux n m) v = true := by
          intro v hv
          simp [c, OutputVar] at hv
          subst v
          exact hy
        have : False := hcl hp
        exact False.elim this
      · have hyfalse : y j = false := by cases hbit : y j <;> simp_all
        simp [SpecValue, hyfalse]
    | some t =>
      have himp : ∀ i ∈ t, y j = true → x i = true := by
        intro i hi hy
        let c : HClause (GraphVar n m 0) := ⟨{OutputVar j}, some (InputVar i)⟩
        have hc : c ∈ SpecClauseSet spec := by
          change ∃ j', match spec j' with
            | none => c = ⟨{OutputVar j'}, none⟩
            | some t' =>
                (∃ i' ∈ t', c = ⟨{OutputVar j'}, some (InputVar i')⟩) ∨
                  c = ⟨t'.image InputVar, some (OutputVar j')⟩
          refine ⟨j, ?_⟩
          rw [hs]
          exact Or.inl ⟨i, hi, rfl⟩
        have hcl := h c hc
        apply hcl
        intro v hv
        simp [c, OutputVar] at hv
        subst v
        exact hy
      have hfinal : (∀ i ∈ t, x i = true) → y j = true := by
        intro hall
        let c : HClause (GraphVar n m 0) := ⟨t.image InputVar, some (OutputVar j)⟩
        have hc : c ∈ SpecClauseSet spec := by
          exact ⟨j, by simp [c, hs]⟩
        have hcl := h c hc
        apply hcl
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact hall i hi
      cases hy : y j
      · have hnot : ¬∀ i ∈ t, x i = true := by
          intro hall
          have := hfinal hall
          simp [hy] at this
        change false = ConjOn t x
        unfold ConjOn
        rw [if_neg hnot]
      · have hall : ∀ i ∈ t, x i = true := by
          intro i hi
          exact himp i hi hy
        change true = ConjOn t x
        unfold ConjOn
        rw [if_pos hall]
  · intro hout c hc
    change ∃ j, match spec j with
      | none => c = ⟨{OutputVar j}, none⟩
      | some t =>
          (∃ i ∈ t, c = ⟨{OutputVar j}, some (InputVar i)⟩) ∨
            c = ⟨t.image InputVar, some (OutputVar j)⟩ at hc
    rcases hc with ⟨j, hj⟩
    cases hs : spec j with
    | none =>
      simp only [hs] at hj
      have hceq : c = ⟨{OutputVar j}, none⟩ := hj
      subst c
      have hy : y j = false := by simpa [SpecValue, hs] using hout j
      change (∀ v ∈ ({OutputVar j} : Finset (GraphVar n m 0)),
        Assign x y (@ZeroAux n m) v = true) → False
      intro hp
      have hbit : y j = true := by
        have hv := hp (OutputVar j) (by simp [OutputVar])
        simpa [Assign, OutputVar] using hv
      simp [hy] at hbit
    | some t =>
      simp only [hs] at hj
      rcases hj with hsingle | hfinal
      · obtain ⟨i, hi, hceq⟩ := hsingle
        subst c
        have houtj : y j = ConjOn t x := by
          simpa [SpecValue, hs] using hout j
        change (∀ v ∈ ({OutputVar j} : Finset (GraphVar n m 0)),
          Assign x y (@ZeroAux n m) v = true) →
            Assign x y (@ZeroAux n m) (InputVar i) = true
        intro hp
        have hy : y j = true := by
          have hv := hp (OutputVar j) (by simp [OutputVar])
          simpa [Assign, OutputVar] using hv
        have hconj : ConjOn t x = true := by rw [← houtj, hy]
        have hall : ∀ i ∈ t, x i = true := by
          simpa [ConjOn] using hconj
        have hxi := hall i hi
        simpa [Assign, InputVar] using hxi
      · subst c
        have houtj : y j = ConjOn t x := by
          simpa [SpecValue, hs] using hout j
        change (∀ v ∈ t.image InputVar, Assign x y (@ZeroAux n m) v = true) →
          Assign x y (@ZeroAux n m) (OutputVar j) = true
        intro hp
        have hall : ∀ i ∈ t, x i = true := by
          intro i hi
          have hv := hp (InputVar i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          simpa [Assign, InputVar] using hv
        have hconj : ConjOn t x = true := by
          change (if ∀ i ∈ t, x i = true then true else false) = true
          rw [if_pos hall]
        have hy : y j = true := by rw [houtj]; exact hconj
        simpa [Assign, OutputVar] using hy

theorem assign_zero_aux {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool)
    (z : Fin 0 → Bool) :
    Assign x y z = Assign x y (@ZeroAux n m) := by
  funext v
  cases v with
  | inl i => rfl
  | inr v =>
    cases v with
    | inl j => rfl
    | inr a => exact Fin.elim0 a

theorem vector_shape_horn_representable {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool))
    (hshape : VectorShape f) : HornGraphRepresentable f := by
  obtain ⟨spec, hspec⟩ := hshape
  refine ⟨0, SpecClauseSet spec, ?_⟩
  intro x y
  constructor
  · intro hxy
    subst y
    refine ⟨ZeroAux, (spec_cnf_iff spec x (f x)).2 ?_⟩
    intro j
    exact hspec x j
  · rintro ⟨z, hz⟩
    have hz' : CNFSat (SpecClauseSet spec) (Assign x y (@ZeroAux n m)) := by
      rw [assign_zero_aux x y z] at hz
      exact hz
    have hout := (spec_cnf_iff spec x y).1 hz'
    funext j
    calc
      f x j = SpecValue (spec j) x := hspec x j
      _ = y j := (hout j).symm

theorem solution {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) :
    HornGraphRepresentable f ↔ VectorShape f := by
  constructor
  · intro h
    exact meet_preserving_vector_shape f (horn_projection_meet_preserving f h)
  · exact vector_shape_horn_representable f

end P08A

theorem solution {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) :
    P08A.HornGraphRepresentable f ↔ P08A.VectorShape f :=
  P08A.solution f

#print axioms solution
