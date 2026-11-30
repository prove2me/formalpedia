-- Prove2me | solution 1 for Kyprianou.Ch06.weightedFiniteMarkRectangleExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:05:08.816687+00:00
-- url     : https://prove2.me/submissions/1fd8ca3a-2843-40aa-b965-0f5ccd818923

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Equality on weighted finite mark rectangles implies equality on every
measurable event of the full mark vector. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (k : Nat)
    (Y Z : Omega → Fin k → E) (hY : Measurable Y) (hZ : Measurable Z)
    (A B : Set Omega) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hrect : ∀ C : Fin k → Set E, (∀ i, MeasurableSet (C i)) →
      P (A ∩ {w | ∀ i, Y w i ∈ C i}) =
      P (B ∩ {w | ∀ i, Z w i ∈ C i})) :
    ∀ C : Set (Fin k → E), MeasurableSet C →
      P (A ∩ Y ⁻¹' C) = P (B ∩ Z ⁻¹' C) := by
  let mu := Measure.map Y (P.restrict A)
  let nu := Measure.map Z (P.restrict B)
  have hM : mu = nu := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin k => {s : Set E | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨C, hC, rfl⟩
      have hC' (i : Fin k) : MeasurableSet (C i) := hC i (mem_univ i)
      have hm : MeasurableSet (Set.pi univ C) :=
        MeasurableSet.pi (to_countable univ) fun i _ => hC' i
      change Measure.map Y (P.restrict A) (Set.pi univ C) =
        Measure.map Z (P.restrict B) (Set.pi univ C)
      rw [Measure.map_apply hY hm, Measure.map_apply hZ hm,
        Measure.restrict_apply (hY hm), Measure.restrict_apply (hZ hm)]
      simpa [Set.inter_comm, Set.preimage, Set.mem_univ_pi] using hrect C hC'
    · have hh := hrect (fun _ => univ) (fun _ => MeasurableSet.univ)
      change Measure.map Y (P.restrict A) univ = Measure.map Z (P.restrict B) univ
      rw [Measure.map_apply hY MeasurableSet.univ,Measure.map_apply hZ MeasurableSet.univ]
      simpa using hh
  intro C hC
  have hh := congrArg (fun m : Measure (Fin k → E) => m C) hM
  change Measure.map Y (P.restrict A) C = Measure.map Z (P.restrict B) C at hh
  rw [Measure.map_apply hY hC,Measure.map_apply hZ hC,
    Measure.restrict_apply (hY hC),Measure.restrict_apply (hZ hC)] at hh
  simpa [Set.inter_comm] using hh
