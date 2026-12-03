-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularClockPriorSectionsV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jonats Zerep
-- created : 2026-12-03T02:21:21.71883+00:00
-- url     : https://prove2.me/submissions/5c4aadb3-c99c-42ab-94f1-20d592c4ba01
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_1a.hex_3b.Thm_Kyprianou_Ch06_Bridges_regularClockPriorSectionAERepresentableV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (s : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    ∀ t : NNReal, MeasurableSet[F t]
      ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) := by
  intro t
  obtain ⟨B, hB, hnull⟩ :=
    Kyprianou.Ch06.Bridges.regularClockPriorSectionAERepresentableV3
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular s A hA t
  -- The two halves of the symmetric difference are P-null, hence F t-measurable
  -- by completeness; the section is their assembly around B.
  have h1 : P (B \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)})) = 0 :=
    measure_mono_null Set.subset_union_right hnull
  have h2 : P (({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ B) = 0 :=
    measure_mono_null Set.subset_union_left hnull
  have hSeq : ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)})
      = (B \ (B \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)})))
        ∪ (({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ B) := by
    ext x
    simp only [Set.mem_union, Set.mem_diff]
    constructor
    · intro hx
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, fun h => h.2 hx⟩
      · exact Or.inr ⟨hx, hxB⟩
    · rintro (⟨hxB, hx⟩ | ⟨hx, -⟩)
      · exact by_contra fun hxS => hx ⟨hxB, hxS⟩
      · exact hx
  rw [hSeq]
  exact (hB.diff (hComplete t _ h1)).union (hComplete t _ h2)
