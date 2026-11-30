-- Prove2me | solution 1 for Kyprianou.Ch06.continuousClockNaturalFiltrationAndPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:23:52.966713+00:00
-- url     : https://prove2.me/submissions/0e139ce4-2418-4f53-80b5-2938ad4a711f

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_02.hex_20.Thm_Kyprianou_Ch06_continuousClockObservableFromDelayedContacts
import Theorems.hex_91.hex_34.Thm_Kyprianou_Ch06_rawNNRealVersionAfterNullAugmentation
import Theorems.hex_04.hex_f0.Thm_FamousTheorems_doob_dynkin_lemma
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Recover the continuous clock in the completed natural filtration and
recover each deterministic clock value as a raw measurable path functional. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let Y : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
    ∃ G : Filtration NNReal m,
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y G ∧
      IsRightContinuousFiltration (fun t => G t) ∧
      (∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (G t) A) ∧
      (∀ t, @Measurable Omega ℝ (G t) inferInstance (X t)) ∧
      (∀ t, @Measurable Omega NNReal (G t) inferInstance (L t)) ∧
      ∀ t, ∃ f : (NNReal → ℝ) → NNReal, Measurable f ∧
        ∀ᵐ w ∂P, L t w = f (fun u => X u w) := by
  classical
  let Y : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨G,hG,hGR,hGF⟩ := Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hRC : IsRightContinuousFiltration (fun t => G t) := by
    intro t
    apply le_antisymm
    · exact le_iInf fun u => G.mono u.2.le
    · have h := hGR.RC t
      rw [Filtration.rightCont_eq] at h
      apply le_trans _ h
      apply le_iInf
      intro j
      apply le_iInf
      intro hj
      exact iInf_le (fun u : {u : NNReal // t < u} => G u.1) ⟨j,hj⟩
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (G t) A := by
    obtain ⟨N,hAN,hN,hNP⟩ := exists_measurable_superset_of_null hA
    rw [hG t]
    apply (show MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega, @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N} ≤ _ from le_sup_right)
    exact MeasurableSpace.measurableSet_generateFrom ⟨N,hN,hNP,hAN⟩
  have hEq : ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [Y,ht,hw]
    · simp [Y,ht]
  have hAdapt : ∀ t, @Measurable Omega ℝ (G t) inferInstance (X t) := by
    intro t
    exact (Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P G Y hY hG X hEq hX.1).1 t
  have hContact (a : NNReal) : IsStopTime (fun t => G t) (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})) :=
    (WorkerC.delayedContactStopNatural P G X hX hG ⟨hGF,hRC⟩ hComplete hAdapt a).1
  have hLA (t : NNReal) : @Measurable Omega NNReal (G t) inferInstance (L t) := by
    obtain ⟨V,hV,hVL⟩ := continuousClockObservableFromDelayedContacts
      P F (fun t => G t) X L hX hL hCont hGF hRC hContact t
    intro B hB
    let A := (L t) ⁻¹' B
    let D := V ⁻¹' B
    have he : A =ᵐ[P] D := by
      filter_upwards [hVL] with w hw
      change (L t w ∈ B) = (V w ∈ B)
      rw [hw]
    have hn : P (A \ D) = 0 := by
      apply measure_mono_null (t := {w | ¬ (A w = D w)}) _ (ae_iff.mp he)
      intro w hw
      exact fun hh => hw.2 ((Iff.of_eq hh).mp hw.1)
    have hn' : P (D \ A) = 0 := by
      apply measure_mono_null (t := {w | ¬ (A w = D w)}) _ (ae_iff.mp he)
      intro w hw
      exact fun hh => hw.2 ((Iff.of_eq hh).mpr hw.1)
    have hset : A = (D \ (D \ A)) ∪ (A \ D) := by ext w; simp; tauto
    change @MeasurableSet Omega (G t) A
    rw [hset]
    exact ((hV hB).diff (hComplete t _ hn')).union (hComplete t _ hn)
  refine ⟨G,hG,hRC,hComplete,hAdapt,hLA,?_⟩
  intro t
  have hm : @Measurable Omega NNReal
      (PerfCorrMSQ.natFiltr Y t ⊔ MeasurableSpace.generateFrom {S : Set Omega |
        ∃ N : Set Omega, @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N})
      inferInstance (L t) := by
    rw [← hG t]
    exact hLA t
  obtain ⟨v,hv,hveq⟩ := @rawNNRealVersionAfterNullAugmentation Omega m P
    (PerfCorrMSQ.natFiltr Y t) (L t) hm
  let p : Omega → (NNReal → ℝ) := fun w u => Y u w
  have hle : PerfCorrMSQ.natFiltr Y t ≤ MeasurableSpace.comap p inferInstance := by
    unfold PerfCorrMSQ.natFiltr
    apply iSup_le
    intro u
    apply iSup_le
    intro hu
    intro A hA
    obtain ⟨B,hB,he⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact MeasurableSpace.measurableSet_comap.mpr ⟨(fun z : NNReal → ℝ => z u) ⁻¹' B,
      measurable_pi_apply u hB,he⟩
  obtain ⟨f,hf,hfv⟩ := FamousTheorems.doob_dynkin_lemma (hv.mono hle le_rfl)
  refine ⟨f,hf,?_⟩
  filter_upwards [hveq,hEq] with w hw he
  have hp : p w = fun u => X u w := funext fun u => (he u).symm
  rw [← hw,hfv,Function.comp_apply,hp]
