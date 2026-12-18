-- Prove2me | solution 1 for FoxmanQFT.eq_6_38
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:07:48.124663+00:00
-- url     : https://prove2.me/submissions/3dd6f859-8918-4fc3-b0cd-9b3e41ebac8e

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis
import Theorems.hex_4b.hex_63.Thm_SemisimpleQFT_lemma_2_13

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexConjugate Matrix

open SemisimpleQFT

namespace L419

variable {n : ℕ}

/-- Collapse the three rows of the stack of `D` over `one`: rows 1 and 2 are identified. -/
def φ (a : Fin 3 × Fin n) : Vertex n := (decide (a.1 ≠ 0), a.2)

lemma φ_upper (u : Vertex n) : φ (upper u) = u := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, upper]

lemma φ_outer (u : Vertex n) : φ (outer u) = u := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, outer]

lemma φ_lower (u : Vertex n) : φ (lower u) = (true, u.2) := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, lower]

lemma stackRel_one_imp (D : Diagram n) (a b : Fin 3 × Fin n) (h : stackRel D (one n) a b) :
    D (φ a) (φ b) := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · rw [φ_upper, φ_upper]; exact huv
  · rw [φ_lower, φ_lower]
    have : u.2 = v.2 := huv
    rw [this]

lemma eqv_one_imp (D : Diagram n) (a b : Fin 3 × Fin n) (h : Relation.EqvGen (stackRel D (one n)) a b) :
    D (φ a) (φ b) := by
  induction h with
  | rel x y hxy => exact stackRel_one_imp D x y hxy
  | refl x => exact D.refl' _
  | symm x y _ ih => exact D.symm' ih
  | trans x y z _ _ ih1 ih2 => exact D.trans' ih1 ih2

lemma outer_upper_eqv (D : Diagram n) (u : Vertex n) :
    Relation.EqvGen (stackRel D (one n)) (outer u) (upper u) := by
  rcases u with ⟨b, j⟩
  cases b
  · have : outer ((false, j) : Vertex n) = upper (false, j) := by simp [outer, upper]
    rw [this]; exact Relation.EqvGen.refl _
  · apply Relation.EqvGen.rel
    right
    refine ⟨(true, j), (false, j), ?_, ?_, ?_⟩
    · simp [lower, outer]
    · simp [lower, upper]
    · show (true, j).2 = (false, j).2
      rfl

lemma comp_one (D : Diagram n) : comp D (one n) = D := by
  apply Setoid.ext
  intro u v
  show Relation.EqvGen (stackRel D (one n)) (outer u) (outer v) ↔ D u v
  constructor
  · intro h
    have := eqv_one_imp D _ _ h
    rwa [φ_outer, φ_outer] at this
  · intro h
    refine Relation.EqvGen.trans _ _ _ (outer_upper_eqv D u) ?_
    refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (outer_upper_eqv D v))
    apply Relation.EqvGen.rel
    left
    exact ⟨u, v, rfl, rfl, h⟩

lemma loops_one (D : Diagram n) : loops D (one n) = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨r, j⟩
    by_cases hr : r = 1
    · subst hr
      have h2 : Quotient.mk (stack D (one n)) ((2 : Fin 3), j) =
          Quotient.mk (stack D (one n)) ((1 : Fin 3), j) := by
        apply Quotient.sound
        show Relation.EqvGen (stackRel D (one n)) ((2 : Fin 3), j) ((1 : Fin 3), j)
        have e1 := outer_upper_eqv D ((true, j) : Vertex n)
        simpa [outer, upper] using e1
      have := hc _ h2
      simp at this
    · exact hr (hc (r, j) rfl)

section SW

open Classical

variable {d : ℕ}

/-- The labeling of the three rows of the stack by `x` (row 0), `z` (row 1), `y` (row 2). -/
def L3 (x z y : Fin n → Fin d) (a : Fin 3 × Fin n) : Fin d :=
  if a.1 = 0 then x a.2 else if a.1 = 1 then z a.2 else y a.2

def lab (x y : Fin n → Fin d) (u : Vertex n) : Fin d := if u.1 then y u.2 else x u.2

lemma lab_upper (x z y : Fin n → Fin d) (u : Vertex n) : lab x z u = L3 x z y (upper u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, upper]

lemma lab_lower (x z y : Fin n → Fin d) (u : Vertex n) : lab z y u = L3 x z y (lower u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, lower]

lemma lab_outer (x z y : Fin n → Fin d) (u : Vertex n) : lab x y u = L3 x z y (outer u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, outer]

lemma schur_entry (D : Diagram n) (x y : Fin n → Fin d) :
    schurDiagram d D x y = if (∀ u v : Vertex n, D u v → lab x y u = lab x y v) then 1 else 0 := by
  unfold schurDiagram
  simp only [Matrix.of_apply, lab]
  congr

/-- Respecting the generating relation is respecting the stack. -/
lemma resp_iff (D E : Diagram n) (f : Fin 3 × Fin n → Fin d) :
    ((∀ u v : Vertex n, D u v → f (upper u) = f (upper v)) ∧
      (∀ u v : Vertex n, E u v → f (lower u) = f (lower v))) ↔
    ∀ a b, (stack D E) a b → f a = f b := by
  constructor
  · rintro ⟨h1, h2⟩ a b hab
    have key : ∀ a b, Relation.EqvGen (stackRel D E) a b → f a = f b := by
      intro a b h
      induction h with
      | rel x y hxy =>
        rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · exact h1 u v huv
        · exact h2 u v huv
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact key a b hab
  · intro h
    refine ⟨fun u v huv => h _ _ ?_, fun u v huv => h _ _ ?_⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl ⟨u, v, rfl, rfl, huv⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨u, v, rfl, rfl, huv⟩)

def IsLoop (D E : Diagram n) (c : Quotient (stack D E)) : Prop :=
  ∀ a : Fin 3 × Fin n, Quotient.mk (stack D E) a = c → a.1 = 1

lemma exists_nonmid (D E : Diagram n) (c : Quotient (stack D E)) (h : ¬ IsLoop D E c) :
    ∃ a : Fin 3 × Fin n, Quotient.mk (stack D E) a = c ∧ a.1 ≠ 1 := by
  by_contra hne
  apply h
  intro a ha
  by_contra h1
  exact hne ⟨a, ha, h1⟩

/-- The value on rows 0 and 2. -/
def Lxy (x y : Fin n → Fin d) (a : Fin 3 × Fin n) : Fin d := if a.1 = 0 then x a.2 else y a.2

lemma L3_nonmid (x z y : Fin n → Fin d) (a : Fin 3 × Fin n) (h : a.1 ≠ 1) : L3 x z y a = Lxy x y a := by
  unfold L3 Lxy
  by_cases h0 : a.1 = 0
  · simp [h0]
  · simp [h0, h]

lemma nonmid_outer (a : Fin 3 × Fin n) (h : a.1 ≠ 1) : ∃ u : Vertex n, outer u = a := by
  rcases a with ⟨r, j⟩
  fin_cases r
  · exact ⟨(false, j), by simp [outer]⟩
  · exact absurd rfl h
  · exact ⟨(true, j), by simp [outer]⟩

/-- The consistency of the outer labels. -/
def Pc (D E : Diagram n) (x y : Fin n → Fin d) : Prop :=
  ∀ u v : Vertex n, (stack D E) (outer u) (outer v) → lab x y u = lab x y v

noncomputable def Vf (D E : Diagram n) (x y : Fin n → Fin d)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) (c : Quotient (stack D E)) : Fin d :=
  if h : IsLoop D E c then g ⟨c, h⟩ else Lxy x y (Classical.choose (exists_nonmid D E c h))

noncomputable def zOf (D E : Diagram n) (x y : Fin n → Fin d)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) : Fin n → Fin d :=
  fun j => Vf D E x y g (Quotient.mk (stack D E) ((1 : Fin 3), j))

lemma L3_zOf (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) (a : Fin 3 × Fin n) :
    L3 x (zOf D E x y g) y a = Vf D E x y g (Quotient.mk (stack D E) a) := by
  by_cases ha : a.1 = 1
  · rcases a with ⟨r, j⟩
    simp only at ha
    subst ha
    simp [L3, zOf]
  · rw [L3_nonmid _ _ _ _ ha]
    have hnl : ¬ IsLoop D E (Quotient.mk (stack D E) a) := fun hl => ha (hl a rfl)
    unfold Vf
    rw [dif_neg hnl]
    have hspec := Classical.choose_spec (exists_nonmid D E _ hnl)
    set a0 := Classical.choose (exists_nonmid D E _ hnl)
    obtain ⟨u, hu⟩ := nonmid_outer a ha
    obtain ⟨v, hv⟩ := nonmid_outer a0 hspec.2
    have hst : (stack D E) (outer u) (outer v) := by
      rw [hu, hv]
      exact Quotient.exact hspec.1.symm
    have := hP u v hst
    rw [lab_outer x x y u, lab_outer x x y v, hu, hv, L3_nonmid _ _ _ _ ha,
      L3_nonmid _ _ _ _ hspec.2] at this
    exact this

lemma zOf_valid (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) :
    ∀ a b, (stack D E) a b → L3 x (zOf D E x y g) y a = L3 x (zOf D E x y g) y b := by
  intro a b hab
  rw [L3_zOf D E x y hP, L3_zOf D E x y hP]
  congr 1
  exact Quotient.sound hab

lemma out_row (D E : Diagram n) (c : {c : Quotient (stack D E) // IsLoop D E c}) :
    (Quotient.out c.1).1 = 1 := c.2 _ (Quotient.out_eq _)

noncomputable def countEquiv (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y) :
    {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} ≃
      ({c : Quotient (stack D E) // IsLoop D E c} → Fin d) where
  toFun z := fun c => z.1 (Quotient.out c.1).2
  invFun g := ⟨zOf D E x y g, zOf_valid D E x y hP g⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    apply Subtype.ext
    funext j
    show Vf D E x y (fun c => z (Quotient.out c.1).2) (Quotient.mk (stack D E) ((1 : Fin 3), j)) = z j
    unfold Vf
    split_ifs with hl
    · -- loop class: the representative is a middle vertex in the same class
      set c : {c : Quotient (stack D E) // IsLoop D E c} := ⟨_, hl⟩
      have hrow := out_row D E c
      have hcls : (stack D E) (Quotient.out c.1) ((1 : Fin 3), j) := Quotient.exact (Quotient.out_eq _)
      have := hz _ _ hcls
      have e : Quotient.out c.1 = ((1 : Fin 3), (Quotient.out c.1).2) := Prod.ext hrow rfl
      rw [e] at this
      simpa [L3] using this
    · have hspec := Classical.choose_spec (exists_nonmid D E _ hl)
      set a0 := Classical.choose (exists_nonmid D E _ hl)
      have hcls : (stack D E) a0 ((1 : Fin 3), j) := Quotient.exact hspec.1
      have := hz _ _ hcls
      rw [L3_nonmid _ _ _ _ hspec.2] at this
      simpa [L3] using this
  right_inv g := by
    funext c
    show Vf D E x y g (Quotient.mk (stack D E) ((1 : Fin 3), (Quotient.out c.1).2)) = g c
    have hrow := out_row D E c
    have e : ((1 : Fin 3), (Quotient.out c.1).2) = Quotient.out c.1 := Prod.ext hrow.symm rfl
    rw [e, Quotient.out_eq]
    unfold Vf
    rw [dif_pos c.2]

lemma term_eq (D E : Diagram n) (x y z : Fin n → Fin d) :
    schurDiagram d D x z * schurDiagram d E z y =
      if (∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b) then 1 else 0 := by
  rw [schur_entry, schur_entry]
  have h1 : (∀ u v : Vertex n, D u v → lab x z u = lab x z v) ↔
      (∀ u v : Vertex n, D u v → L3 x z y (upper u) = L3 x z y (upper v)) := by
    simp only [lab_upper x z y]
  have h2 : (∀ u v : Vertex n, E u v → lab z y u = lab z y v) ↔
      (∀ u v : Vertex n, E u v → L3 x z y (lower u) = L3 x z y (lower v)) := by
    simp only [lab_lower x z y]
  by_cases hA : ∀ u v : Vertex n, D u v → lab x z u = lab x z v
  · by_cases hB : ∀ u v : Vertex n, E u v → lab z y u = lab z y v
    · rw [if_pos hA, if_pos hB, if_pos ((resp_iff D E _).mp ⟨h1.mp hA, h2.mp hB⟩), one_mul]
    · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (h2.mpr ((resp_iff D E _).mpr h).2)), mul_zero]
  · rw [if_neg hA, if_neg (fun h => hA (h1.mpr ((resp_iff D E _).mpr h).1)), zero_mul]

lemma valid_imp_Pc (D E : Diagram n) (x y z : Fin n → Fin d)
    (hz : ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b) : Pc D E x y := by
  intro u v huv
  rw [lab_outer x z y u, lab_outer x z y v]
  exact hz _ _ huv

theorem schur_mul (D E : Diagram n) :
    schurDiagram d D * schurDiagram d E = ((d : ℂ) ^ loops D E) • schurDiagram d (comp D E) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [term_eq]
  rw [Finset.sum_boole]
  have hcomp : schurDiagram d (comp D E) x y = if Pc D E x y then 1 else 0 := by
    rw [schur_entry]
    exact if_congr Iff.rfl rfl rfl
  rw [hcomp]
  have hcard : (Finset.univ.filter (fun z : Fin n → Fin d =>
      ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b)).card =
      Fintype.card {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} :=
    (Fintype.card_subtype _).symm
  rw [hcard]
  by_cases hP : Pc D E x y
  · rw [if_pos hP, mul_one, Fintype.card_congr (countEquiv D E x y hP), Fintype.card_fun,
      Fintype.card_fin]
    have : loops D E = Fintype.card {c : Quotient (stack D E) // IsLoop D E c} := by
      rw [Fintype.card_eq_nat_card]
      rfl
    rw [this]
    push_cast
    ring
  · rw [if_neg hP, mul_zero]
    have : IsEmpty {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} :=
      ⟨fun z => hP (valid_imp_Pc D E x y z.1 z.2)⟩
    rw [Fintype.card_eq_zero]
    simp

end SW

section Hom

variable {d : ℕ}

lemma schur_add (x y : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (x + y) = schur d x + schur d y := by
  unfold schur
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma schur_smul (c : ℂ) (x : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (c • x) = c • schur d x := by
  unfold schur
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma schur_zero : schur d (0 : Matrix (Diagram n) (Diagram n) ℂ) = 0 := by
  unfold schur
  simp

lemma schurDiagram_one : schurDiagram d (one n) = 1 := by
  ext x y
  rw [schur_entry]
  by_cases h : x = y
  · subst h
    rw [if_pos, Matrix.one_apply_eq]
    intro u v huv
    have : u.2 = v.2 := huv
    simp [lab, this]
  · rw [if_neg, Matrix.one_apply_ne h]
    intro hc
    apply h
    funext j
    have := hc (false, j) (true, j) rfl
    simpa [lab] using this

lemma schur_one : schur d (1 : Matrix (Diagram n) (Diagram n) ℂ) = 1 := by
  unfold schur
  rw [Finset.sum_eq_single (one n)]
  · simp [schurDiagram_one]
  · intro D _ hD
    rw [Matrix.one_apply_ne hD, zero_smul]
  · simp

lemma schur_leftMul (D : Diagram n) : schur d (leftMul d D) = schurDiagram d D := by
  unfold schur
  rw [Finset.sum_eq_single D]
  · simp [leftMul, comp_one, loops_one]
  · intro D' _ hD'
    simp only [leftMul, Matrix.of_apply, comp_one]
    rw [if_neg (Ne.symm hD'), zero_smul]
  · simp

lemma schur_mul_left (D : Diagram n) (y : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (leftMul d D * y) = schurDiagram d D * schur d y := by
  unfold schur
  simp only [Matrix.mul_apply, leftMul, Matrix.of_apply]
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, schur_mul]
  -- LHS: Σ_C (Σ_E [comp D E = C] d^loops * y E one) • S C
  simp only [ite_mul, zero_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  rw [Finset.sum_eq_single (comp D E)]
  · rw [if_pos rfl, smul_smul, mul_comm]
  · intro C _ hC
    rw [if_neg (Ne.symm hC), zero_smul]
  · simp

lemma schur_mul_adjoin (S : Set (Diagram n)) (x : Matrix (Diagram n) (Diagram n) ℂ)
    (hx : x ∈ diagramAlgebra S d) :
    ∀ y : Matrix (Diagram n) (Diagram n) ℂ, schur d (x * y) = schur d x * schur d y := by
  unfold diagramAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨D, _, rfl⟩ := hx
    intro y
    rw [schur_mul_left, schur_leftMul]
  | algebraMap r =>
    intro y
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, schur_smul, schur_smul, schur_one,
      smul_mul_assoc, one_mul]
  | add x1 x2 _ _ ih1 ih2 =>
    intro y
    rw [add_mul, schur_add, schur_add, ih1, ih2, add_mul]
  | mul x1 x2 _ _ ih1 ih2 =>
    intro y
    rw [mul_assoc, ih1, ih2, ih1 x2, mul_assoc]

end Hom

section Op

variable {d : ℕ}

def flip (u : Vertex n) : Vertex n := (!u.1, u.2)

lemma flip_flip (u : Vertex n) : flip (flip u) = u := by
  rcases u with ⟨b, j⟩; simp [flip]

lemma op_rel (D : Diagram n) (u v : Vertex n) : (op D) u v ↔ D (flip u) (flip v) := Iff.rfl

lemma lab_flip (x y : Fin n → Fin d) (u : Vertex n) : lab x y (flip u) = lab y x u := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, flip]

lemma schurDiagram_op (D : Diagram n) : schurDiagram d (op D) = (schurDiagram d D)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, schur_entry, schur_entry]
  have hiff : (∀ u v : Vertex n, (op D) u v → lab x y u = lab x y v) ↔
      (∀ u v : Vertex n, D u v → lab y x u = lab y x v) := by
    constructor
    · intro h u v huv
      have := h (flip u) (flip v) (by rw [op_rel, flip_flip, flip_flip]; exact huv)
      rwa [lab_flip, lab_flip] at this
    · intro h u v huv
      rw [op_rel] at huv
      have := h _ _ huv
      rwa [lab_flip, lab_flip] at this
  by_cases h : ∀ u v : Vertex n, D u v → lab y x u = lab y x v
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

lemma brauer_op (D : Diagram n) (hD : IsBrauer D) : IsBrauer (op D) := by
  intro v
  obtain ⟨w, hw, hiff⟩ := hD (flip v)
  refine ⟨flip w, ?_, ?_⟩
  · intro h
    apply hw
    rw [← h, flip_flip]
  · intro u
    rw [op_rel, hiff (flip u)]
    constructor
    · rintro (h | h)
      · left; rw [← flip_flip u, h, flip_flip]
      · right; rw [← flip_flip u, h]
    · rintro (h | h)
      · left; rw [h]
      · right; rw [h, flip_flip]

lemma op_mem {S : Set (Diagram n)} (hS : IsStdFamily n d S) (D : Diagram n) (hD : D ∈ S) :
    op D ∈ S := by
  rcases hS with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨r, _, rfl, _⟩
  · trivial
  · intro i hi
    show D (flip (false, i)) (flip (true, i))
    exact D.symm' (hD i hi)
  · exact brauer_op D hD
  · refine ⟨brauer_op D hD.1, ?_⟩
    intro u v huv hne
    have hne' : flip u ≠ flip v := by
      intro h; apply hne; rw [← flip_flip u, h, flip_flip]
    have := hD.2 (flip u) (flip v) huv hne'
    simp only [flip] at this
    rw [this]
    cases u.1 <;> cases v.1 <;> simp

end Op

section Final

variable {d : ℕ}

lemma star_exists {S : Set (Diagram n)} (hS : IsStdFamily n d S) {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (diagramAlgebra S d) Λ J) (hF : IsOrthogonalForm F)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d) :
    ∃ (y : Matrix (Diagram n) (Diagram n) ℂ) (hy : y ∈ diagramAlgebra S d),
      F.rep ⟨y, hy⟩ = (F.rep ⟨x, hx⟩)ᴴ ∧ schur d y = (schur d x)ᴴ := by
  have hx' := hx
  unfold diagramAlgebra at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hmem =>
    obtain ⟨D, hD, rfl⟩ := hmem
    have hop := op_mem hS D hD
    refine ⟨leftMul d (op D), Algebra.subset_adjoin ⟨op D, hop, rfl⟩, ?_, ?_⟩
    · exact hF ⟨D, hD⟩ hop
    · rw [schur_leftMul, schur_leftMul, schurDiagram_op]
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ (star r), Subalgebra.algebraMap_mem _ _, ?_, ?_⟩
    · have e1 : (⟨algebraMap ℂ (Matrix (Diagram n) (Diagram n) ℂ) (star r),
          Subalgebra.algebraMap_mem _ _⟩ : diagramAlgebra S d) = algebraMap ℂ _ (star r) := rfl
      have e2 : (⟨algebraMap ℂ (Matrix (Diagram n) (Diagram n) ℂ) r, hx⟩ : diagramAlgebra S d) =
          algebraMap ℂ _ r := rfl
      rw [e1, e2, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, schur_smul, schur_smul,
        schur_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  | add x1 x2 h1 h2 ih1 ih2 =>
    obtain ⟨y1, hy1, hr1, hs1⟩ := ih1 h1
    obtain ⟨y2, hy2, hr2, hs2⟩ := ih2 h2
    refine ⟨y1 + y2, add_mem hy1 hy2, ?_, ?_⟩
    · have e1 : (⟨y1 + y2, add_mem hy1 hy2⟩ : diagramAlgebra S d) = ⟨y1, hy1⟩ + ⟨y2, hy2⟩ := rfl
      have e2 : (⟨x1 + x2, hx⟩ : diagramAlgebra S d) = ⟨x1, h1⟩ + ⟨x2, h2⟩ := rfl
      rw [e1, e2, map_add, map_add, hr1, hr2, Matrix.conjTranspose_add]
    · rw [schur_add, schur_add, hs1, hs2, Matrix.conjTranspose_add]
  | mul x1 x2 h1 h2 ih1 ih2 =>
    obtain ⟨y1, hy1, hr1, hs1⟩ := ih1 h1
    obtain ⟨y2, hy2, hr2, hs2⟩ := ih2 h2
    refine ⟨y2 * y1, mul_mem hy2 hy1, ?_, ?_⟩
    · have e1 : (⟨y2 * y1, mul_mem hy2 hy1⟩ : diagramAlgebra S d) = ⟨y2, hy2⟩ * ⟨y1, hy1⟩ := rfl
      have e2 : (⟨x1 * x2, hx⟩ : diagramAlgebra S d) = ⟨x1, h1⟩ * ⟨x2, h2⟩ := rfl
      rw [e1, e2, map_mul, map_mul, hr1, hr2, Matrix.conjTranspose_mul]
    · rw [schur_mul_adjoin S y2 hy2, schur_mul_adjoin S x1 h1, hs1, hs2, Matrix.conjTranspose_mul]

lemma schur_E_star {S : Set (Diagram n)} (hS : IsStdFamily n d S) {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (diagramAlgebra S d) Λ J) (hF : IsOrthogonalForm F)
    (i j : J) (hij : F.lab i = F.lab j) :
    schur d (F.E j i).1 = (schur d (F.E i j).1)ᴴ := by
  obtain ⟨y, hy, hrep, hsch⟩ := star_exists hS F hF (F.E i j).1 (F.E i j).2
  have : (⟨y, hy⟩ : diagramAlgebra S d) = F.E j i := by
    apply F.rep_injective
    rw [hrep, F.rep_E hij.symm]
    have e : (⟨(F.E i j).1, (F.E i j).2⟩ : diagramAlgebra S d) = F.E i j := rfl
    rw [e, F.rep_E hij]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2, eq_comm]
  rw [← this]
  exact hsch

lemma trace_idem {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) (hP : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  have h3 : LinearMap.trace ℂ (m → ℂ) (Matrix.toLin' P) = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ m), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [← h3, h2]
  rfl

theorem lem419 {S : Set (Diagram n)} {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : IsStdFamily n d S) (hF : IsOrthogonalForm F)
    (i j k l : J) (hij : F.lab i = F.lab j) (hkl : F.lab k = F.lab l) :
    schurInner d (F.E i j).1 (F.E k l).1 = if i = k ∧ j = l then (schurMult F i : ℂ) else 0 := by
  have hmul := (SemisimpleQFT.lemma_2_13 F).1
  -- schur of a product of subalgebra elements
  have sm : ∀ a b : diagramAlgebra S d, schur d (a * b).1 = schur d a.1 * schur d b.1 := by
    intro a b
    exact schur_mul_adjoin S a.1 a.2 b.1
  unfold schurInner
  rw [← schur_E_star hS F hF i j hij, ← sm]
  rw [hmul j i k l hij.symm hkl]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos ⟨rfl, rfl⟩]
      -- trace S(E_jj) = trace S(E_ii) = rank S(E_ii)
      have e1 : F.E j j = F.E j i * F.E i j := by rw [hmul j i i j hij.symm hij, if_pos rfl]
      have e2 : F.E i i = F.E i j * F.E j i := by rw [hmul i j j i hij hij.symm, if_pos rfl]
      rw [e1, sm, Matrix.trace_mul_comm, ← sm, ← e2]
      apply trace_idem
      rw [← sm, hmul i i i i rfl rfl, if_pos rfl]
    · rw [if_neg (fun h => hjl h.2)]
      have e1 : F.E j l = F.E j j * F.E j l := by
        rw [hmul j j j l rfl (hij.symm.trans hkl), if_pos rfl]
      rw [e1, sm, Matrix.trace_mul_comm, ← sm, hmul j l j j (hij.symm.trans hkl) rfl,
        if_neg (Ne.symm hjl)]
      show Matrix.trace (schur d (0 : Matrix (Diagram n) (Diagram n) ℂ)) = 0
      rw [schur_zero, Matrix.trace_zero]
  · rw [if_neg hik, if_neg (fun h => hik h.1)]
    show Matrix.trace (schur d (0 : Matrix (Diagram n) (Diagram n) ℂ)) = 0
    rw [schur_zero, Matrix.trace_zero]

end Final

end L419

namespace E638

open L419 FoxmanQFT

variable {n : ℕ} {d : ℕ}

lemma schur_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (∑ i ∈ s, f i) = ∑ i ∈ s, schur d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schur_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, schur_add, ih]

variable {S : Set (Diagram n)} {Λ J : Type*} [Fintype J] [DecidableEq J]

lemma sm (F : FourierData (diagramAlgebra S d) Λ J) (a b : diagramAlgebra S d) :
    schur d (a * b).1 = schur d a.1 * schur d b.1 := schur_mul_adjoin S a.1 a.2 b.1

lemma tr_E_eq (F : FourierData (diagramAlgebra S d) Λ J) (i j : J) (hij : F.lab i = F.lab j) :
    Matrix.trace (schur d (F.E i i).1) = Matrix.trace (schur d (F.E j j).1) := by
  have hmul := (SemisimpleQFT.lemma_2_13 F).1
  have e1 : F.E i i = F.E i j * F.E j i := by rw [hmul i j j i hij hij.symm, if_pos rfl]
  have e2 : F.E j j = F.E j i * F.E i j := by rw [hmul j i i j hij.symm hij, if_pos rfl]
  rw [e1, e2, sm F, sm F, Matrix.trace_mul_comm]

lemma mult_eq_tr (F : FourierData (diagramAlgebra S d) Λ J) (i : J) :
    (schurMult F i : ℂ) = Matrix.trace (schur d (F.E i i).1) := by
  have hmul := (SemisimpleQFT.lemma_2_13 F).1
  unfold schurMult
  rw [trace_idem]
  rw [← sm F, hmul i i i i rfl rfl, if_pos rfl]

lemma multOf_eq (F : FourierData (diagramAlgebra S d) Λ J) (i : J) :
    (multOf F (F.lab i) : ℂ) = Matrix.trace (schur d (F.E i i).1) := by
  unfold multOf
  rw [mult_eq_tr]
  exact tr_E_eq F _ _ (Classical.choose_spec (F.lab_surjective (F.lab i)))

section Chain

variable {level : ℕ → Set (Diagram n)} {V : Type} [Finite V] {B : Bratteli V} {mm : ℕ}

lemma path_eq {t : ℕ} (p q : B.Path (t + 1)) (h1 : p.trunc = q.trunc) (h2 : p.last = q.last) :
    p = q := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h2
  · have := congrFun (congrArg Subtype.val h1) j
    exact this

def extend {t : ℕ} (P : B.Path t) (ρ : B.Vtx (t + 1)) (hρ : B.edge t P.last ρ.1) :
    B.Path (t + 1) :=
  ⟨fun i => if h : i.val < t + 1 then Subtype.val P ⟨i.val, h⟩ else ρ.1,
    fun i => by
      by_cases h : i.val < t + 1
      · simp only [dif_pos h]
        exact (Subtype.property P).1 ⟨i.val, h⟩
      · simp only [dif_neg h]
        have : i.val = t + 1 := by omega
        rw [this]
        exact ρ.2,
    fun i => by
      by_cases h : i.val + 1 < t + 1
      · have h0 : (Fin.castSucc i).val < t + 1 := by simp; omega
        have h1 : (Fin.succ i).val < t + 1 := by simp; omega
        simp only [dif_pos h0, dif_pos h1]
        have := (Subtype.property P).2 ⟨i.val, by omega⟩
        convert this using 2 <;> exact Fin.ext (by simp)
      · have h0 : (Fin.castSucc i).val < t + 1 := by simpa using i.isLt
        have h1 : ¬ (Fin.succ i).val < t + 1 := by simp; omega
        simp only [dif_pos h0, dif_neg h1]
        have hi : i.val = t := by omega
        have : (⟨(Fin.castSucc i).val, h0⟩ : Fin (t + 1)) = Fin.last t := by
          apply Fin.ext; simp [hi]
        rw [this]
        simp only [Fin.val_castSucc, hi]
        exact hρ⟩

lemma extend_trunc {t : ℕ} (P : B.Path t) (ρ : B.Vtx (t + 1)) (hρ : B.edge t P.last ρ.1) :
    (extend P ρ hρ).trunc = P := by
  apply Subtype.ext
  funext i
  show (if h : (Fin.castSucc i).val < t + 1 then Subtype.val P ⟨(Fin.castSucc i).val, h⟩ else ρ.1) =
    Subtype.val P i
  rw [dif_pos (by simpa using i.isLt)]
  rfl

lemma extend_last {t : ℕ} (P : B.Path t) (ρ : B.Vtx (t + 1)) (hρ : B.edge t P.last ρ.1) :
    (extend P ρ hρ).last = ρ.1 := by
  show (if h : (Fin.last (t + 1)).val < t + 1 then Subtype.val P ⟨(Fin.last (t + 1)).val, h⟩
    else ρ.1) = ρ.1
  rw [dif_neg (by simp)]

lemma edge_of_path {t : ℕ} (p : B.Path (t + 1)) : B.edge t p.trunc.last p.last := by
  have := (Subtype.property p).2 (Fin.last t)
  simpa [Bratteli.Path.last, Bratteli.Path.trunc] using this

variable (G : GTSystem mm (fun t => diagramAlgebra (level t) d) B)

lemma decomp (hmono : ∀ t, level t ⊆ level (t + 1)) (t : ℕ) (ht : t + 1 ≤ mm) (P : B.Path t) :
    ((G.F t (Nat.le_of_succ_le ht)).E P P).1 =
      ∑ p ∈ Finset.univ.filter (fun p : B.Path (t + 1) => p.trunc = P), ((G.F (t + 1) ht).E p p).1 := by
  classical
  set F0 := G.F t (Nat.le_of_succ_le ht) with hF0
  set F1 := G.F (t + 1) ht with hF1
  set x := F0.E P P with hx
  have hmono' : diagramAlgebra (level t) d ≤ diagramAlgebra (level (t + 1)) d :=
    Algebra.adjoin_mono (Set.image_mono (hmono t))
  have hx1 : x.1 ∈ diagramAlgebra (level (t + 1)) d := hmono' x.2
  have key : (⟨x.1, hx1⟩ : diagramAlgebra (level (t + 1)) d) =
      ∑ p ∈ Finset.univ.filter (fun p : B.Path (t + 1) => p.trunc = P), F1.E p p := by
    apply F1.rep_injective
    rw [map_sum]
    have hE : ∀ p : B.Path (t + 1), F1.rep (F1.E p p) = Matrix.single p p (1 : ℂ) :=
      fun p => F1.rep_E rfl
    simp only [hE]
    ext p q
    rw [Matrix.sum_apply]
    have hrhs : (∑ r ∈ Finset.univ.filter (fun p : B.Path (t + 1) => p.trunc = P),
        Matrix.single r r (1 : ℂ) p q) = if p = q ∧ p.trunc = P then 1 else 0 := by
      rw [Finset.sum_filter]
      by_cases hpq : p = q ∧ p.trunc = P
      · rw [if_pos hpq, Finset.sum_eq_single p]
        · rw [if_pos hpq.2, Matrix.single_apply, if_pos ⟨rfl, hpq.1⟩]
        · intro r _ hr
          split_ifs with h
          · rw [Matrix.single_apply, if_neg]; rintro ⟨h1, _⟩; exact hr h1
          · rfl
        · simp
      · rw [if_neg hpq]
        apply Finset.sum_eq_zero
        intro r _
        split_ifs with h
        · rw [Matrix.single_apply, if_neg]
          rintro ⟨h1, h2⟩
          apply hpq
          subst h1; subst h2
          exact ⟨rfl, h⟩
        · rfl
    rw [hrhs]
    by_cases hl : F1.lab p = F1.lab q
    · have hlast : p.last = q.last := by
        rw [← G.lab_eq (t + 1) ht p, ← G.lab_eq (t + 1) ht q]
        exact congrArg Subtype.val hl
      have had := G.adapted t ht x.1 x.2 hx1 p q hlast
      by_cases htl : p.trunc.last = q.trunc.last
      · rw [had.1 htl]
        have e : (⟨x.1, x.2⟩ : diagramAlgebra (level t) d) = x := rfl
        rw [e, hx, F0.rep_E rfl, Matrix.single_apply]
        by_cases h2 : P = p.trunc ∧ P = q.trunc
        · rw [if_pos h2, if_pos]
          refine ⟨path_eq p q (h2.1.symm.trans h2.2) hlast, h2.1.symm⟩
        · rw [if_neg h2, if_neg]
          rintro ⟨h3, h4⟩
          apply h2
          subst h3
          exact ⟨h4.symm, h4.symm⟩
      · rw [had.2 htl, if_neg]
        rintro ⟨h3, _⟩
        subst h3
        exact htl rfl
    · rw [F1.rep_block _ p q hl, if_neg]
      rintro ⟨h3, _⟩
      subst h3
      exact hl rfl
  have := congrArg Subtype.val key
  simp only at this
  rw [this]
  push_cast
  rfl

lemma sum_bij_paths (t : ℕ) (ht : t + 1 ≤ mm) (P : B.Path t) (f : B.Vtx (t + 1) → ℂ) :
    ∑ p ∈ Finset.univ.filter (fun p : B.Path (t + 1) => p.trunc = P), f ((G.F (t + 1) ht).lab p) =
      ∑ ρ : B.Vtx (t + 1), (open Classical in if B.edge t P.last ρ.1 then f ρ else 0) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => (G.F (t + 1) ht).lab p)
    (fun ρ hρ => extend P ρ (Finset.mem_filter.mp hρ).2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [G.lab_eq (t + 1) ht p, ← hp.2]
    exact edge_of_path p
  · intro ρ hρ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, extend_trunc P ρ _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    apply path_eq
    · rw [extend_trunc, hp.2]
    · rw [extend_last, G.lab_eq (t + 1) ht p]
  · intro ρ hρ
    apply Subtype.ext
    rw [G.lab_eq (t + 1) ht, extend_last]
  · intro p hp
    rfl

theorem branching (hmono : ∀ t, level t ⊆ level (t + 1)) (t : ℕ) (ht : t + 1 ≤ mm)
    (ht' : t ≤ mm) (σ : B.Vtx t) (hσ : 0 < multOf (G.F t ht') σ) :
    ∑ ρ : B.Vtx (t + 1),
      (open Classical in if B.edge t σ.1 ρ.1 then
        (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t ht') σ else 0) = 1 := by
  classical
  set F0 := G.F t ht' with hF0
  set F1 := G.F (t + 1) ht with hF1
  obtain ⟨P, hP⟩ := F0.lab_surjective σ
  have hPl : P.last = σ.1 := by rw [← G.lab_eq t ht' P, hP]
  -- the multiplicity identity over ℂ
  have hC : (multOf F0 σ : ℂ) = ∑ ρ : B.Vtx (t + 1),
      (if B.edge t σ.1 ρ.1 then (multOf F1 ρ : ℂ) else 0) := by
    rw [← hP, multOf_eq F0 P]
    have hd := decomp G hmono t ht P
    have e0 : F0 = G.F t (Nat.le_of_succ_le ht) := rfl
    rw [e0, hd, schur_sum, Matrix.trace_sum]
    have e1 : ∀ p : B.Path (t + 1), Matrix.trace (schur d ((G.F (t + 1) ht).E p p).1) =
        (multOf F1 (F1.lab p) : ℂ) := fun p => (multOf_eq F1 p).symm
    rw [Finset.sum_congr rfl (fun p _ => e1 p)]
    rw [sum_bij_paths G t ht P (fun ρ => (multOf F1 ρ : ℂ))]
    rw [hP, hPl]
  have hN : multOf F0 σ = ∑ ρ : B.Vtx (t + 1), (if B.edge t σ.1 ρ.1 then multOf F1 ρ else 0) := by
    have : ((multOf F0 σ : ℕ) : ℂ) = ((∑ ρ : B.Vtx (t + 1),
        (if B.edge t σ.1 ρ.1 then multOf F1 ρ else 0) : ℕ) : ℂ) := by
      rw [hC]; push_cast; rfl
    exact_mod_cast this
  have hR : (multOf F0 σ : ℝ) = ∑ ρ : B.Vtx (t + 1),
      (if B.edge t σ.1 ρ.1 then (multOf F1 ρ : ℝ) else 0) := by
    rw [hN]; push_cast; rfl
  have hpos : (0 : ℝ) < multOf F0 σ := by exact_mod_cast hσ
  have : ∑ ρ : B.Vtx (t + 1), (if B.edge t σ.1 ρ.1 then (multOf F1 ρ : ℝ) / multOf F0 σ else 0) =
      (∑ ρ : B.Vtx (t + 1), (if B.edge t σ.1 ρ.1 then (multOf F1 ρ : ℝ) else 0)) / multOf F0 σ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    split_ifs <;> simp
  rw [this, ← hR, div_self hpos.ne']

end Chain

section Mono

lemma hasStrand_rel {n : ℕ} (j : Fin n) (D : Diagram n) (h : HasStrand j D) : D (false, j) (true, j) :=
  (h (true, j)).mpr (Or.inr rfl)

lemma partition_mono (n : ℕ) : ∀ t, partitionLevel n t ⊆ partitionLevel n (t + 1) := by
  intro t D hD
  obtain ⟨h1, h2⟩ := hD
  refine ⟨fun j hj => h1 j (by omega), fun hodd j hj => ?_⟩
  exact hasStrand_rel j D (h1 j (by omega))

lemma brauer_mono (n : ℕ) : ∀ t, brauerLevel n t ⊆ brauerLevel n (t + 1) := by
  intro t D hD
  exact ⟨hD.1, fun j hj => hD.2 j (by omega)⟩

lemma ws_mono (r t : ℕ) : (walledSizes r t).1 ≤ (walledSizes r (t + 1)).1 ∧
    (walledSizes r t).2 ≤ (walledSizes r (t + 1)).2 := by
  unfold walledSizes
  split_ifs <;> simp <;> omega

lemma walled_mono (r N : ℕ) : ∀ t, walledLevel r N t ⊆ walledLevel r N (t + 1) := by
  intro t D hD
  refine ⟨hD.1, fun j hj => hD.2 j ?_⟩
  have := ws_mono r t
  rcases hj with ⟨h1, h2⟩ | h3
  · left; exact ⟨by omega, h2⟩
  · right; omega

end Mono

end E638

open FoxmanQFT
open SemisimpleQFT

open Classical in
theorem solution :
    (∀ (n d t : ℕ), 2 * n < d + 2 → (ht : t + 1 ≤ 2 * n) →
      ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
      ∀ σ : (partitionBratteli n).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (partitionBratteli n).Vtx (t + 1),
          (if (partitionBratteli n).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) ∧
    (∀ (n d t : ℕ), n < d → (ht : t + 1 ≤ n) →
      ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
      ∀ σ : (brauerBratteli n).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (brauerBratteli n).Vtx (t + 1),
          (if (brauerBratteli n).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) ∧
    (∀ (r s d t : ℕ), r ≤ s → r + s < d + 2 → (ht : t + 1 ≤ r + s) →
      ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)),
        IsWalledOrthoBasis G →
      ∀ σ : (walledBratteli r (r + s)).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (walledBratteli r (r + s)).Vtx (t + 1),
          (if (walledBratteli r (r + s)).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) :=
  ⟨fun n d t _ ht G _ σ hσ => E638.branching G (E638.partition_mono n) t ht _ σ hσ,
   fun n d t _ ht G _ σ hσ => E638.branching G (E638.brauer_mono n) t ht _ σ hσ,
   fun r s d t _ _ ht G _ σ hσ => E638.branching G (E638.walled_mono r (r + s)) t ht _ σ hσ⟩
