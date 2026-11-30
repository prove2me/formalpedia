-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedContactPathIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:28:24.851132+00:00
-- url     : https://prove2.me/submissions/3327f840-6d92-48e8-9bc5-2c2f02fa971b

import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The complete indexed contact time-height sequence is independent of
the independently marked clock's mark sequence, up to measurable versions. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j) :
    ∃ (rate : Real) (M : Nat → Omega → NNReal)
      (T : Omega → Nat → WithTop NNReal) (Y : Omega → Nat → NNReal × NNReal),
      0 < rate ∧ (∀ i, Measurable (M i)) ∧
      (∀ i t, P {w | t < M i w} = ENNReal.ofReal (Real.exp (-rate * (t : Real)))) ∧
      iIndepFun M P ∧ Measurable T ∧ Measurable Y ∧
      IndepFun (fun w i => M i w) (fun w => (T w,Y w)) P ∧
      (∀ᵐ w ∂P, (∀ n, T w n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) ∧
        (∀ n, Y w n = ((T w n).untopD 0,(X ((T w n).untopD 0) w).toNNReal)) ∧
        ∀ t, ( {r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite ∧
          L t w = ∑ i ∈ Finset.range (({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard+1), M i w) := by
  classical
  obtain ⟨rate,hr,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
  obtain ⟨F,hNat,hRC,hF⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (F t) A := by
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom
        ⟨N,hNm,hN,hAN⟩)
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
  have hc : ∀ᵐ w ∂P, ∀ t, ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range (({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        {r | X r w = runningMaximum X r w} ∩ Ioc 0 t := by
      ext u; simp [and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨H,hH,hEq⟩ := Kyprianou.Ch06.WorkerC.indexedContactRawPathFunctional P F X hX
    hNat hF' hComplete hAdapted d hd hpos
    (by filter_upwards [hc] with w hw; exact fun t => (hw t).1)
  obtain ⟨G,hG,hEval⟩ := Kyprianou.Ch06.WorkerC.indexedContactHeightRawPathFunctional H hH
  have hPath : Measurable (fun w t => X t w) := measurable_pi_lambda _ hX.1
  obtain ⟨hi,hind⟩ := Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence P M X hM hX.1 hPrefix hRect
  refine ⟨rate,M,fun w => H (fun t => X t w),fun w => G (fun t => X t w),
    hr,hM,hTail,hi,hH.comp hPath,hG.comp hPath,?_,?_⟩
  · exact hind.comp measurable_id (hH.prodMk hG)
  · filter_upwards [hc,hEq,hX.2.2.2.2] with w hw ht hx
    exact ⟨ht,fun n => hEval (fun t => X t w) (fun t => (hx t).1) n,hw⟩
