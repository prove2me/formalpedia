-- Prove2me | solution 1 for canonicalRegularClockWithCompleteLevyFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:20:06.822396+00:00
-- url     : https://prove2.me/submissions/35263dd5-2f10-44df-b48b-44f544cabc41

import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hRegular : IsRegularFor P X 0 (Ici 0)) :
    ∃ (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) (L : NNReal → Omega → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) ∧
      (∀ t A, P A = 0 → @MeasurableSet Omega (F t) A) ∧
      (∀ t, @Measurable Omega Real (F t) inferInstance (X t)) := by
  classical
  obtain ⟨F,hNat,hRC,hF⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (F t) A := by
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
  have hAdapted (t : NNReal) : @Measurable Omega Real (F t) inferInstance (X t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P
      (fun t w => if t = 0 then 0 else X t w) F hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P (X 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P)]
          apply measure_congr
          filter_upwards [hX.2.1] with w hw
          apply propext
          change (¬ X 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hComplete 0 _ hn).compl
      · apply hComplete 0
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hX.2.1] with w hw
        apply propext
        change X 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [ht] using h
  have hF' : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t) :=
    ⟨hF,fun t => by
      apply le_antisymm
      · exact le_iInf fun u => F.mono u.2.le
      · have hh := hRC.1 t
        rw [Filtration.rightCont_apply] at hh
        have hn : (nhdsWithin t (Ioi t)).NeBot := by infer_instance
        rw [if_pos hn] at hh
        apply le_trans _ hh
        exact le_iInf fun j => le_iInf fun hj => iInf_le (fun u : {u : NNReal // t < u} => F u.1) ⟨j,hj⟩⟩
  obtain ⟨L,hC,_⟩ := ((Kyprianou.Ch06.continuousOrMarkedLocalTimeAtMaximumV2 P
    (fun t => F t) X hX hF' hComplete hAdapted
    (completedNaturalFiltrationFutureRectanglesV1 P F X hX hNat)).1).mpr hRegular
  obtain ⟨hFC,hL,hPath,hNonzero,hRegen⟩ := hC
  have hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0 :=
    hPath.mono (fun _ hw => ⟨hw.1,hw.2.2.1⟩)
  refine ⟨F,L,hNat,?_,hCont,hComplete,hAdapted⟩
  refine ⟨hFC,hF'.2,hL,?_,hNonzero,hRegen,fun _ => hCont,?_⟩
  · filter_upwards [hPath] with w hw
    exact ⟨fun t => hw.1.continuousWithinAt,hw.2.1,hw.2.2.2⟩
  · intro hi
    exfalso
    unfold IsRegularFor at hRegular
    unfold IsIrregularFor at hi
    exact zero_ne_one (hi.symm.trans hRegular)
