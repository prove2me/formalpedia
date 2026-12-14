-- Prove2me | solution 1 for SemisimpleQFT.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:41:11.427476+00:00
-- url     : https://prove2.me/submissions/22fb6e15-867b-40f4-9f71-c865eb16f0fd

import Definitions.hex_87.hex_dc.Def_SemisimpleQFT_Diagram

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_d6c22c44

open SemisimpleQFT

variable {n : ℕ}

/-- The invariant separating the row-0 vertices whose `D₁`-block is not propagating. -/
def T₁ (D₁ : Diagram n) (a : Fin 3 × Fin n) : Prop :=
  a.1 = 0 ∧ ∀ j : Fin n, ¬ D₁ (false, a.2) (true, j)

def E₁ (D₁ : Diagram n) (a b : Fin 3 × Fin n) : Prop :=
  (T₁ D₁ a ∧ T₁ D₁ b ∧ D₁ (false, a.2) (false, b.2)) ∨ (¬ T₁ D₁ a ∧ ¬ T₁ D₁ b)

lemma E₁_of_stackRel (D₁ D₂ : Diagram n) (a b : Fin 3 × Fin n)
    (h : stackRel D₁ D₂ a b) : E₁ D₁ a b := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · rcases u with ⟨_ | _, i⟩ <;> rcases v with ⟨_ | _, j⟩
    · -- top - top
      by_cases ha : T₁ D₁ (upper (false, i))
      · left
        refine ⟨ha, ⟨rfl, ?_⟩, huv⟩
        intro k hk
        exact ha.2 k (D₁.trans huv hk)
      · right
        refine ⟨ha, ?_⟩
        intro hb
        apply ha
        refine ⟨rfl, ?_⟩
        intro k hk
        exact hb.2 k (D₁.trans (D₁.symm huv) hk)
    · -- top - bottom
      right
      refine ⟨fun ha => ha.2 j huv, fun hb => ?_⟩
      exact absurd hb.1 (by simp [upper, lower, outer])
    · -- bottom - top
      right
      refine ⟨fun ha => absurd ha.1 (by simp [upper, lower, outer]), fun hb => hb.2 i (D₁.symm huv)⟩
    · right
      exact ⟨fun ha => absurd ha.1 (by simp [upper, lower, outer]), fun hb => absurd hb.1 (by simp [upper, lower, outer])⟩
  · right
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · rcases u with ⟨_ | _, i⟩ <;> exact absurd ha.1 (by simp [upper, lower, outer])
    · rcases v with ⟨_ | _, i⟩ <;> exact absurd hb.1 (by simp [upper, lower, outer])

lemma E₁_of_eqvGen (D₁ D₂ : Diagram n) (a b : Fin 3 × Fin n)
    (h : Relation.EqvGen (stackRel D₁ D₂) a b) : E₁ D₁ a b := by
  induction h with
  | rel x y hxy => exact E₁_of_stackRel D₁ D₂ x y hxy
  | refl x =>
    by_cases hx : T₁ D₁ x
    · exact Or.inl ⟨hx, hx, D₁.refl _⟩
    · exact Or.inr ⟨hx, hx⟩
  | symm x y _ ih =>
    rcases ih with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, hx, D₁.symm hxy⟩
    · exact Or.inr ⟨hy, hx⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩ <;> rcases ih2 with ⟨hy', hz, hyz⟩ | ⟨hy', hz⟩
    · exact Or.inl ⟨hx, hz, D₁.trans hxy hyz⟩
    · exact absurd hy hy'
    · exact absurd hy' hy
    · exact Or.inr ⟨hx, hz⟩

lemma left_prop (D₁ D₂ : Diagram n) (i j : Fin n) (h : comp D₁ D₂ (false, i) (true, j)) :
    ∃ j', D₁ (false, i) (true, j') := by
  have h' : Relation.EqvGen (stackRel D₁ D₂) (outer (false, i)) (outer (true, j)) := h
  have hE := E₁_of_eqvGen D₁ D₂ _ _ h'
  rcases hE with ⟨_, hb, _⟩ | ⟨ha, _⟩
  · exact absurd hb.1 (by simp [upper, lower, outer])
  · by_contra hcon
    push Not at hcon
    exact ha ⟨rfl, hcon⟩

/-- The invariant separating the row-2 vertices whose `D₂`-block is not propagating. -/
def T₂ (D₂ : Diagram n) (a : Fin 3 × Fin n) : Prop :=
  a.1 = 2 ∧ ∀ i : Fin n, ¬ D₂ (true, a.2) (false, i)

def E₂ (D₂ : Diagram n) (a b : Fin 3 × Fin n) : Prop :=
  (T₂ D₂ a ∧ T₂ D₂ b ∧ D₂ (true, a.2) (true, b.2)) ∨ (¬ T₂ D₂ a ∧ ¬ T₂ D₂ b)

lemma E₂_of_stackRel (D₁ D₂ : Diagram n) (a b : Fin 3 × Fin n)
    (h : stackRel D₁ D₂ a b) : E₂ D₂ a b := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · right
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · rcases u with ⟨_ | _, i⟩ <;> exact absurd ha.1 (by simp [upper, lower, outer])
    · rcases v with ⟨_ | _, i⟩ <;> exact absurd hb.1 (by simp [upper, lower, outer])
  · rcases u with ⟨_ | _, i⟩ <;> rcases v with ⟨_ | _, j⟩
    · right
      exact ⟨fun ha => absurd ha.1 (by simp [upper, lower, outer]), fun hb => absurd hb.1 (by simp [upper, lower, outer])⟩
    · -- middle - bottom
      right
      refine ⟨fun ha => absurd ha.1 (by simp [upper, lower, outer]), fun hb => hb.2 i (D₂.symm huv)⟩
    · -- bottom - middle
      right
      refine ⟨fun ha => ha.2 j huv, fun hb => absurd hb.1 (by simp [upper, lower, outer])⟩
    · -- bottom - bottom
      by_cases ha : T₂ D₂ (lower (true, i))
      · left
        refine ⟨ha, ⟨rfl, ?_⟩, huv⟩
        intro k hk
        exact ha.2 k (D₂.trans huv hk)
      · right
        refine ⟨ha, ?_⟩
        intro hb
        apply ha
        refine ⟨rfl, ?_⟩
        intro k hk
        exact hb.2 k (D₂.trans (D₂.symm huv) hk)

lemma E₂_of_eqvGen (D₁ D₂ : Diagram n) (a b : Fin 3 × Fin n)
    (h : Relation.EqvGen (stackRel D₁ D₂) a b) : E₂ D₂ a b := by
  induction h with
  | rel x y hxy => exact E₂_of_stackRel D₁ D₂ x y hxy
  | refl x =>
    by_cases hx : T₂ D₂ x
    · exact Or.inl ⟨hx, hx, D₂.refl _⟩
    · exact Or.inr ⟨hx, hx⟩
  | symm x y _ ih =>
    rcases ih with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, hx, D₂.symm hxy⟩
    · exact Or.inr ⟨hy, hx⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with ⟨hx, hy, hxy⟩ | ⟨hx, hy⟩ <;> rcases ih2 with ⟨hy', hz, hyz⟩ | ⟨hy', hz⟩
    · exact Or.inl ⟨hx, hz, D₂.trans hxy hyz⟩
    · exact absurd hy hy'
    · exact absurd hy' hy
    · exact Or.inr ⟨hx, hz⟩

lemma right_prop (D₁ D₂ : Diagram n) (i j : Fin n) (h : comp D₁ D₂ (false, i) (true, j)) :
    ∃ i', D₂ (true, j) (false, i') := by
  have h' : Relation.EqvGen (stackRel D₁ D₂) (outer (false, i)) (outer (true, j)) := h
  have hE := E₂_of_eqvGen D₁ D₂ _ _ h'
  rcases hE with ⟨ha, _, _⟩ | ⟨_, hb⟩
  · exact absurd ha.1 (by simp [upper, lower, outer])
  · by_contra hcon
    push Not at hcon
    exact hb ⟨rfl, hcon⟩

/-- The propagating blocks of a diagram. -/
abbrev PB (D : Diagram n) : Type :=
  {c : Quotient D //
    (∃ i : Fin n, Quotient.mk D (false, i) = c) ∧ (∃ i : Fin n, Quotient.mk D (true, i) = c)}

lemma comp_rel_of_PB (D₁ D₂ : Diagram n) (c : PB (comp D₁ D₂)) :
    comp D₁ D₂ (false, c.2.1.choose) (true, c.2.2.choose) :=
  Quotient.exact (c.2.1.choose_spec.trans c.2.2.choose_spec.symm)

noncomputable def mapL (D₁ D₂ : Diagram n) (c : PB (comp D₁ D₂)) : PB D₁ :=
  ⟨Quotient.mk D₁ (false, c.2.1.choose), ⟨_, rfl⟩, by
    obtain ⟨j', hj'⟩ := left_prop D₁ D₂ _ _ (comp_rel_of_PB D₁ D₂ c)
    exact ⟨j', Quotient.sound (D₁.symm hj')⟩⟩

lemma mapL_injective (D₁ D₂ : Diagram n) : Function.Injective (mapL D₁ D₂) := by
  intro c c' hcc'
  have h1 : Quotient.mk D₁ (false, c.2.1.choose) = Quotient.mk D₁ (false, c'.2.1.choose) :=
    congrArg Subtype.val hcc'
  have hD : D₁ (false, c.2.1.choose) (false, c'.2.1.choose) := Quotient.exact h1
  have hst : comp D₁ D₂ (false, c.2.1.choose) (false, c'.2.1.choose) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨_, _, rfl, rfl, hD⟩)
  apply Subtype.ext
  rw [← c.2.1.choose_spec, ← c'.2.1.choose_spec]
  exact Quotient.sound hst

noncomputable def mapR (D₁ D₂ : Diagram n) (c : PB (comp D₁ D₂)) : PB D₂ :=
  ⟨Quotient.mk D₂ (true, c.2.2.choose), by
    obtain ⟨i', hi'⟩ := right_prop D₁ D₂ _ _ (comp_rel_of_PB D₁ D₂ c)
    exact ⟨i', Quotient.sound (D₂.symm hi')⟩, ⟨_, rfl⟩⟩

lemma mapR_injective (D₁ D₂ : Diagram n) : Function.Injective (mapR D₁ D₂) := by
  intro c c' hcc'
  have h1 : Quotient.mk D₂ (true, c.2.2.choose) = Quotient.mk D₂ (true, c'.2.2.choose) :=
    congrArg Subtype.val hcc'
  have hD : D₂ (true, c.2.2.choose) (true, c'.2.2.choose) := Quotient.exact h1
  have hst : comp D₁ D₂ (true, c.2.2.choose) (true, c'.2.2.choose) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨_, _, rfl, rfl, hD⟩)
  apply Subtype.ext
  rw [← c.2.2.choose_spec, ← c'.2.2.choose_spec]
  exact Quotient.sound hst

end P2M_d6c22c44

open P2M_d6c22c44 in
theorem solution {n : ℕ} (D₁ D₂ : Diagram n) :
    pn (comp D₁ D₂) ≤ min (pn D₁) (pn D₂) := by
  apply le_min
  · exact Nat.card_le_card_of_injective (mapL D₁ D₂) (mapL_injective D₁ D₂)
  · exact Nat.card_le_card_of_injective (mapR D₁ D₂) (mapR_injective D₁ D₂)
