-- Prove2me | solution 1 for normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:58:31.062056+00:00
-- url     : https://prove2.me/submissions/484cd37f-8f37-4aa0-a558-51e9355427b2

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Count
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E] (R : Measure W)
    (N : W → Measure (NNReal × E)) (hN : Measurable N) (I : Set E)
    (hAtoms : ∀ᵐ w ∂ R, ∃ A : Set (NNReal × E),
      (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    ∃ (M : W → Measure (NNReal × E)) (S : W → Set (NNReal × E)),
      Measurable M ∧ M =ᵐ[R] N ∧ ∀ w,
      (∀ a ∈ S w, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ S w, ∀ b ∈ S w, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ S w | a.1 ≤ t}.Finite) ∧ M w = Measure.sum (fun a : S w => Measure.dirac a.val) := by
  classical
  let ok (w : W) (A : Set (NNReal × E)) := (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧
    (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧ (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧
    N w = Measure.sum (fun a : A => Measure.dirac a.val)
  let B : Set W := {w | ¬∃ A, ok w A}
  have hb : R B = 0 := ae_iff.mp hAtoms
  obtain ⟨Z,hBZ,hZm,hZ⟩ := exists_measurable_superset_of_null hb
  have hw (w : W) (h : w ∉ Z) : ∃ A, ok w A := by_contra (fun he => h (hBZ he))
  let S (w : W) := if h : w ∉ Z then (hw w h).choose else ∅
  let M (w : W) := if w ∈ Z then (0 : Measure (NNReal × E)) else N w
  have hm : Measurable M := Measurable.ite hZm measurable_const hN
  have ha : ∀ᵐ w ∂ R, w ∉ Z := ae_iff.mpr (by simpa using hZ)
  refine ⟨M,S,hm,ha.mono (fun w h => if_neg h),?_⟩
  intro w
  by_cases z : w ∈ Z
  · have se : S w = ∅ := dif_neg (not_not.mpr z)
    rw [se,show M w = 0 from if_pos z]
    simp
  · have e : S w = (hw w z).choose := dif_pos z
    rw [e,show M w = N w from if_neg z]
    exact (hw w z).choose_spec
