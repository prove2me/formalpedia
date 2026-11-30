-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.optionalExcursionLiftAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:48:53.543884+00:00
-- url     : https://prove2.me/submissions/66a6ae24-5d0c-4a71-a00a-5d9c16cbaf76

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.NullMeasurable
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An optional genuine mark is measurable when its presence event and
raw coordinates are measurable, with the lift identity holding almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [P.IsComplete] (E : Set Omega) (hE : MeasurableSet E)
    (f : Omega → ExcursionMarkDataV2) (hf : Measurable f)
    (g : Omega → Option ExcursionMarkV2)
    (hgood : ∀ᵐ w ∂P,
      (w ∈ E → ∃ m : ExcursionMarkV2, g w = some m ∧ m.val = f w) ∧
      (w ∉ E → g w = none)) : AEMeasurable g P := by
  classical
  have hm : Measurable g := by
    intro A hA
    unfold instMeasurableOptionExcursionV2 at hA
    obtain ⟨B, hB, hBA⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hC' : MeasurableSet (Sum.inl ⁻¹' B : Set ExcursionMarkV2) :=
      measurable_inl hB
    unfold instMeasurableSpaceExcursionMarkV2 at hC'
    obtain ⟨C,hC,hCC⟩ := MeasurableSpace.measurableSet_comap.mp hC'
    let D := if Sum.inr () ∈ B then Eᶜ ∪ (E ∩ f ⁻¹' C) else E ∩ f ⁻¹' C
    have hD : MeasurableSet D := by
      dsimp [D]
      split
      · exact hE.compl.union (hE.inter (hf hC))
      · exact hE.inter (hf hC)
    let N := {w | ¬ ((w ∈ E → ∃ m : ExcursionMarkV2,
      g w = some m ∧ m.val = f w) ∧ (w ∉ E → g w = none))}
    have hN : P N = 0 := ae_iff.mp hgood
    have hn : MeasurableSet N := Measure.isComplete_iff.mp (inferInstance : P.IsComplete) _ hN
    have hbad : MeasurableSet (g ⁻¹' A ∩ N) :=
      Measure.isComplete_iff.mp (inferInstance : P.IsComplete) _ (measure_mono_null inter_subset_right hN)
    have heq : g ⁻¹' A = (D \ N) ∪ (g ⁻¹' A ∩ N) := by
      ext w
      by_cases hNw : w ∈ N
      · simp [hNw]
      · have hg : (w ∈ E → ∃ m : ExcursionMarkV2,
            g w = some m ∧ m.val = f w) ∧ (w ∉ E → g w = none) := by
          simpa [N] using hNw
        have he : w ∈ g ⁻¹' A ↔ w ∈ D := by
          rw [← hBA]
          by_cases hEw : w ∈ E
          · obtain ⟨m,hm,hval⟩ := hg.1 hEw
            have hc : Sum.inl m ∈ B ↔ f w ∈ C := by
              have hh : m ∈ Sum.inl ⁻¹' B ↔ m ∈ (fun z : ExcursionMarkV2 => z.val) ⁻¹' C := by rw [hCC]
              simpa only [mem_preimage, hval] using hh
            simp only [mem_preimage, hm, D]
            by_cases hb : Sum.inr () ∈ B <;> simp [hb,hEw,hc]
          · have hnone := hg.2 hEw
            simp only [mem_preimage, hnone, D]
            by_cases hb : Sum.inr () ∈ B <;> simp [hb,hEw]
        simpa [hNw] using he
    rw [heq]
    exact (hD.diff hn).union hbad
  exact hm.aemeasurable
