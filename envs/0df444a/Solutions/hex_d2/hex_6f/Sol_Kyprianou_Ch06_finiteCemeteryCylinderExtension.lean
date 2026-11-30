-- Prove2me | solution 1 for Kyprianou.Ch06.finiteCemeteryCylinderExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:04:58.160167+00:00
-- url     : https://prove2.me/submissions/1e1ed924-2aff-4ea6-82ad-988fb04e6ac1

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Card
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Complete a finite cylinder law from cylinders whose individual tests omit a
distinguished cemetery point or impose no restriction. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Measure Omega) [IsProbabilityMeasure P]
    (c : E) (m : Nat) (L R : Fin m → Omega → E)
    (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    (h : ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      (∀ i, A i = univ ∨ c ∉ A i) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i}) :
    ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i} := by
  classical
  let bad := fun A : Fin m → Set E => Finset.univ.filter (fun i => A i ≠ univ ∧ c ∈ A i)
  intro A hA
  generalize hn : (bad A).card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hem : bad A = ∅
    · apply h A hA
      intro i
      by_contra! hi
      have hm : i ∈ bad A := by simp [bad, hi]
      rw [hem] at hm
      simp at hm
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hi' : A i ≠ univ ∧ c ∈ A i := by simpa [bad] using hi
      let B := Function.update A i univ
      let C := Function.update A i (A i)ᶜ
      have hB : ∀ j, MeasurableSet (B j) := by
        intro j
        by_cases hj : j = i
        · subst j; simp [B]
        · simpa [B, Function.update_of_ne hj] using hA j
      have hC : ∀ j, MeasurableSet (C j) := by
        intro j
        by_cases hj : j = i
        · subst j; simpa [C] using (hA i).compl
        · simpa [C, Function.update_of_ne hj] using hA j
      have hb : bad B = (bad A).erase i := by
        ext j
        by_cases hj : j = i
        · subst j; simp [bad,B]
        · simp [bad,B,hj]
      have hc : bad C = (bad A).erase i := by
        ext j
        by_cases hj : j = i
        · subst j; simp [bad,C,hi'.2]
        · simp [bad,C,hj]
      have hlt : ((bad A).erase i).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hi
      have eB := ih (bad B).card (hb ▸ hlt) B hB rfl
      have eC := ih (bad C).card (hc ▸ hlt) C hC rfl
      have split (F : Fin m → Omega → E) :
          {w | ∀ j, F j w ∈ A j} =
          {w | ∀ j, F j w ∈ B j} \
          {w | ∀ j, F j w ∈ C j} := by
        ext w
        constructor
        · intro hw
          refine ⟨?_, ?_⟩
          · intro j
            by_cases hj : j = i
            · subst j; simp [B]
            · simpa [B, Function.update_of_ne hj] using hw j
          · intro hh
            exact (show F i w ∉ A i from by simpa [C] using hh i) (hw i)
        · rintro ⟨hw, hnC⟩
          intro j
          by_cases hj : j = i
          · subst j
            by_contra hnA
            apply hnC
            intro k
            by_cases hk : k = i
            · subst k; simpa [C] using hnA
            · simpa [C,B,Function.update_of_ne hk] using hw k
          · simpa [B,Function.update_of_ne hj] using hw j
      have sub (F : Fin m → Omega → E) :
          {w | ∀ j, F j w ∈ C j} ⊆ {w | ∀ j, F j w ∈ B j} := by
        intro w hw j
        by_cases hj : j = i
        · subst j; simp [B]
        · simpa [B,C,Function.update_of_ne hj] using hw j
      have meas (F : Fin m → Omega → E) (hF : ∀ j, Measurable (F j)) :
          MeasurableSet {w | ∀ j, F j w ∈ C j} := by
        have he : {w | ∀ j, F j w ∈ C j} = ⋂ j, F j ⁻¹' C j := by ext w; simp
        rw [he]
        exact MeasurableSet.iInter fun j => hF j (hC j)
      rw [split L,split R,measure_sdiff (sub L) (meas L hL).nullMeasurableSet (measure_ne_top P _),
        measure_sdiff (sub R) (meas R hR).nullMeasurableSet (measure_ne_top P _),eB,eC]
