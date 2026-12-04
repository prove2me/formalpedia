-- Prove2me | solution 1 for Kyprianou.Ch07.completedLawsGiveDeterministicRestartV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:36:13.58227+00:00
-- url     : https://prove2.me/submissions/84d0115c-71fc-4eeb-96c2-ec82f86739f9

import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA



theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ (Y : NNReal → NullMeasurableSpace Ω P → Real)
      (F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))),
      (∀ t, @Measurable _ ℝ (F t) _ (Y t)) ∧
      (∀ᵐ w ∂P.completion, ∀ t, Y t w = X t w) ∧
      (∀ᵐ w ∂P.completion, Y 0 w = 0) ∧
      (∀ᵐ w ∂P.completion, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t) ∧
      ∀ (s : NNReal) (B : Set (NullMeasurableSpace Ω P)), MeasurableSet[F s] B →
        Measure.map (fun w u => Y (s + u) w - Y s w) (P.completion.restrict B) =
          P.completion B • Measure.map (fun w u => Y u w) P.completion := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P Set.univ = 1
    exact measure_univ⟩
  let pi : NullMeasurableSpace Ω P → Ω := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  have hC := realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  obtain ⟨Y,hY,hyme,he⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1
    P.completion (fun t z => X t (pi z)) hC
  obtain ⟨F,hNat⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P.completion Y hyme
  have hAdapt : ∀ t : NNReal, Measurable[F t] (Y t) := by
    intro t
    apply (comap_measurable (Y t)).mono _ le_rfl
    rw [hNat t]
    exact le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)
  refine ⟨Y,F,hAdapt,he,?_,?_,?_⟩
  · filter_upwards [he,hC.2.1] with w hw h0
    exact (hw 0).trans h0
  · filter_upwards [he,hC.2.2.2.2] with w hw hc
    intro t
    have hf : (fun u => Y u w) = fun u => X u (pi w) := funext hw
    rw [hf]
    exact (hc t).1
  · exact Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P.completion F Y hY hNat

