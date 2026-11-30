-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.pairClockBorelIndependenceOfFiniteSurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:59:09.610319+00:00
-- url     : https://prove2.me/submissions/dca2d47a-b1d1-4657-8ec0-62ea9324538b

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Theorems.hex_bb.hex_a4.Thm_Kyprianou_Ch06_pairClockEventIndependenceOfRectanglesV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Independence on finite upper rectangles extends to all Borel clock events. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (D : Set Omega)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hD : MeasurableSet D)
    (hpos : ∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ 0 < g w)
    (h : ∀ s t : NNReal,
      P ({w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} ∩ D) =
        P {w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} * P D) :
    ∀ U : Set (WithTop NNReal × WithTop NNReal), MeasurableSet U →
      P ({w | (f w, g w) ∈ U} ∩ D) = P {w | (f w, g w) ∈ U} * P D := by
  apply Kyprianou.Ch06.pairClockEventIndependenceOfRectanglesV1 P f g D hf hg hD
  intro S T hS hT
  rcases hS with rfl | ⟨s, rfl⟩
  · rcases hT with rfl | ⟨t, rfl⟩
    · simp
    · induction t using WithTop.recTopCoe with
      | top => simp
      | coe t =>
        have he : {w | f w ∈ (univ : Set (WithTop NNReal)) ∧ g w ∈ Ioi (t : WithTop NNReal)}
            =ᵐ[P] {w | (0 : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} := by
          filter_upwards [hpos] with w hw
          apply propext
          change (_ ∧ (t : WithTop NNReal) < g w) ↔ (0 < f w ∧ (t : WithTop NNReal) < g w)
          simp [hw.1]
        rw [measure_congr (he.inter (EventuallyEq.rfl : D =ᵐ[P] D)), measure_congr he]
        exact h 0 t
  · rcases hT with rfl | ⟨t, rfl⟩
    · induction s using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        have he : {w | f w ∈ Ioi (s : WithTop NNReal) ∧ g w ∈ (univ : Set (WithTop NNReal))}
            =ᵐ[P] {w | (s : WithTop NNReal) < f w ∧ (0 : WithTop NNReal) < g w} := by
          filter_upwards [hpos] with w hw
          apply propext
          change ((s : WithTop NNReal) < f w ∧ _) ↔ ((s : WithTop NNReal) < f w ∧ 0 < g w)
          simp [hw.2]
        rw [measure_congr (he.inter (EventuallyEq.rfl : D =ᵐ[P] D)), measure_congr he]
        exact h s 0
    · induction s using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe
      · simp
      · simp
      · simp
      · exact h _ _
