-- Prove2me | solution 1 for PvsNP.binary_synchronous_guard_classification
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:41.911993+00:00
-- url     : https://prove2.me/submissions/958ae378-aac4-49cb-95b6-a3e661503186

import Mathlib

set_option autoImplicit false

namespace PvsNP.CompressedGuardDichotomy

variable {A B : Type*}

/-- Completing any three corners of an allowed rectangle is allowed. -/
def Rectangular (R : A → B → Prop) : Prop :=
  ∀ a a' b b', R a b → R a b' → R a' b → R a' b'

private theorem shared_column_same_row (R : A → B → Prop) (h : Rectangular R)
    {a a' : A} {b : B} (left : R a b) (right : R a' b) :
    {c : B | R a c} = {c : B | R a' c} := by
  ext c
  exact ⟨fun yes => h a a' b c left yes right, fun yes => h a' a b c right yes left⟩

/-- A rectangular guard is a pointwise equality of two independent label maps.
The absent label on the right accounts for isolated right symbols. -/
theorem rectangular_iff_independent_labels (R : A → B → Prop) :
    Rectangular R ↔ ∃ (left : A → Option (Set B)) (right : B → Option (Set B)),
      ∀ a b, R a b ↔ left a = right b := by
  classical
  constructor
  · intro rect
    refine ⟨(fun a => some {c | R a c}),
      (fun b => if h : ∃ a, R a b then some {c | R (Classical.choose h) c} else none), ?_⟩
    intro a b
    dsimp only
    split_ifs with h
    · constructor
      · intro yes
        exact congrArg some (shared_column_same_row R rect yes (Classical.choose_spec h))
      · intro same
        have rows := Option.some.inj same
        have right : b ∈ {c | R (Classical.choose h) c} := Classical.choose_spec h
        change b ∈ {c | R a c}
        rw [rows]
        exact right
    · have no : ¬ R a b := fun yes => h ⟨a, yes⟩
      simp [no]
  · rintro ⟨left, right, label⟩ a a' b b' ab ab' a'b
    exact (label a' b').mpr <|
      ((label a' b).mp a'b).trans (((label a b).mp ab).symm.trans ((label a b').mp ab'))

/-- Any nonrectangular guard contains a restriction allowing exactly the three
Boolean pairs other than simultaneous ones. -/
theorem nonrectangular_iff_boolean_disjointness (R : A → B → Prop) :
    ¬ Rectangular R ↔ ∃ (left : Bool → A) (right : Bool → B),
      ∀ a b, R (left a) (right b) ↔ ¬ (a = true ∧ b = true) := by
  classical
  constructor
  · intro h
    unfold Rectangular at h
    push Not at h
    obtain ⟨a, a', b, b', ab, ab', a'b, missing⟩ := h
    refine ⟨(fun s => if s then a' else a), (fun t => if t then b' else b), ?_⟩
    intro s t
    cases s <;> cases t <;> simp [ab, ab', a'b, missing]
  · rintro ⟨left, right, allowed⟩ rect
    have fits : R (left true) (right true) :=
      rect (left false) (left true) (right false) (right true)
        ((allowed false false).mpr (by simp))
        ((allowed false true).mpr (by simp))
        ((allowed true false).mpr (by simp))
    simpa using (allowed true true).mp fits

theorem synchronous_guard_iff_equal_label_words {C : Type*} (R : A → B → Prop)
    (left : A → C) (right : B → C)
    (label : ∀ a b, R a b ↔ left a = right b) (u : List A) (v : List B) :
    List.Forall₂ R u v ↔ u.map left = v.map right := by
  rw [← List.forall₂_eq_eq_eq]
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  constructor
  · exact List.Forall₂.imp (fun a b => (label a b).mp)
  · exact List.Forall₂.imp (fun a b => (label a b).mpr)

end PvsNP.CompressedGuardDichotomy

theorem solution {A B : Type} (R : A → B → Prop) :
    let fills := ∀ a a' b b', R a b → R a b' → R a' b → R a' b'
    (fills ↔ ∃ (left : A → Option (Set B)) (right : B → Option (Set B)),
      ∀ a b, R a b ↔ left a = right b) ∧
    (¬ fills ↔ ∃ (left : Bool → A) (right : Bool → B),
      ∀ a b, R (left a) (right b) ↔ ¬ (a = true ∧ b = true)) := by
  exact ⟨PvsNP.CompressedGuardDichotomy.rectangular_iff_independent_labels R,
    PvsNP.CompressedGuardDichotomy.nonrectangular_iff_boolean_disjointness R⟩
