-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.positiveOccupationContactWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:37:52.505643+00:00
-- url     : https://prove2.me/submissions/36675065-4192-42e8-bb9f-8db3dd95b770

import Theorems.hex_8c.hex_21.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAfterNaturalStop
import Theorems.hex_c5.hex_9e.Thm_Kyprianou_Ch06_WorkerC3_physicalMeasureTranslate
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.AEMeasurable
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- In any fixed open time window that contains a maximum contact,
the maximum-contact occupation is positive almost surely. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0)) (a b : NNReal) :
    ∀ᵐ w ∂P, (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        (MaximumContactTimes X w ∩ Icc a b) := by
  classical
  let Xc : NNReal → NullMeasurableSpace Ω P → ℝ := X
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hmap (f : Ω → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Ω P => f w) = P.map f := by
    have hm : Measurable (fun w : NullMeasurableSpace Ω P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hm hA,Measure.map_apply hf hA]
    rfl
  have hXc : IsRealLevyProcess P.completion Xc := by
    refine ⟨fun t _ h => (hX.1 t h).nullMeasurableSet,hX.2.1,?_,hX.2.2.2.1,hX.2.2.2.2⟩
    intro s t
    change P.completion.map (fun w : NullMeasurableSpace Ω P => X (s+t) w-X s w) =
      P.completion.map (fun w : NullMeasurableSpace Ω P => X t w)
    calc
      _ = P.map (fun w => X (s+t) w-X s w) :=
        hmap (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))
      _ = P.map (X t) := hX.2.2.1 s t
      _ = _ := (hmap (X t) (hX.1 t)).symm
  have hirrc : IsIrregularFor P.completion Xc 0 (Iio 0) := hirr
  let Y : NNReal → NullMeasurableSpace Ω P → ℝ := fun t w => if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y P.completion := Bridges.realLevySourceToPublished P.completion Xc hXc
  obtain ⟨G,hG,hGR,hGF⟩ := Bridges.completedNaturalFiltrationForNormalisation P.completion Xc hXc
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
  have hComplete (t : NNReal) (A : Set (NullMeasurableSpace Ω P))
      (hA : P.completion A = 0) : @MeasurableSet _ (G t) A := by
    obtain ⟨N,hAN,hN,hNP⟩ := exists_measurable_superset_of_null hA
    rw [hG t]
    apply (show MeasurableSpace.generateFrom {S : Set (NullMeasurableSpace Ω P) |
      ∃ N : Set (NullMeasurableSpace Ω P), MeasurableSet N ∧ P.completion N = 0 ∧ S ⊆ N} ≤ _ from le_sup_right)
    exact MeasurableSpace.measurableSet_generateFrom ⟨N,hN,hNP,hAN⟩
  have hEq : ∀ᵐ w ∂P.completion, ∀ t, Xc t w = Y t w := by
    filter_upwards [hXc.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [Y,ht,hw]
    · simp [Y,ht]
  have hAdapt : ∀ t, @Measurable _ ℝ (G t) inferInstance (Xc t) :=
    (Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P.completion G Y hY hG Xc hEq hXc.1).1
  let τ : NullMeasurableSpace Ω P → WithTop NNReal := fun w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a ≤ t ∧ Xc t w = runningMaximum Xc t w})
  have hτ := WorkerC.delayedContactStopNatural P.completion G Xc hXc hG ⟨hGF,hRC⟩
    hComplete hAdapt a
  have hStop : IsStoppingTime G τ := by
    intro t
    exact hτ.1 t
  have hPos := WorkerC3.positiveOccupationAfterNaturalStop P.completion Xc hXc hirrc G hG τ hStop
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
  have hAll : ∀ᵐ w ∂P.completion, (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes Xc w) →
      0 < μ (MaximumContactTimes Xc w ∩ Icc a b) := by
    filter_upwards [hτ.2,hPos,hXc.2.2.2.2] with w hw hp hreg
    rintro ⟨t,ht,hcontact⟩
    have htau : τ w ≤ (t : WithTop NNReal) := sInf_le ⟨t,⟨ht.1.le,hcontact⟩,rfl⟩
    have hfin : τ w ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) htau
    let c := (τ w).untopD 0
    have hct : c ≤ t := by
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hfin
      change (τ w).untopD 0 ≤ t
      rw [← hv]
      rw [← hv] at htau
      exact WithTop.coe_le_coe.mp htau
    have hcb : c < b := hct.trans_lt ht.2
    have ha : a ≤ c := (hw hfin).1
    have hC : Xc c w = runningMaximum Xc c w := (hw hfin).2
    let r := b-c
    have hr : 0 < r := tsub_pos_iff_lt.mpr hcb
    let Z : NNReal → NullMeasurableSpace Ω P → ℝ := fun u v =>
      Xc ((τ v).untopD 0 + u) v-Xc ((τ v).untopD 0) v
    have hPos' : 0 < μ (MaximumContactTimes Z w ∩ Icc 0 r) := hp hfin r hr
    have hb (u : NNReal) : BddAbove ((fun v => Xc v w) '' Icc 0 u) := by
      have hl (v : NNReal) : ∃ l : ℝ, Tendsto (fun z => Xc z w) (nhdsWithin v (Iio v)) (𝓝 l) := by
        rcases (hreg v).2 with hv | h
        · subst v
          exact ⟨Xc 0 w,by simp⟩
        · exact h
      have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun v => Xc v w) (fun v => (hreg v).1) hl u
      apply hh.mono
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    have hshift := WorkerC1.maximumRestartAtContact Xc w c hC hb
    have hSub : (fun u : NNReal => c+u) '' (MaximumContactTimes Z w ∩ Icc 0 r) ⊆
        MaximumContactTimes Xc w ∩ Icc a b := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨?_,ha.trans (le_add_of_nonneg_right bot_le),?_⟩
      · exact (hshift u).2.mp hu.1
      · have h := add_le_add_right hu.2.2 c
        exact h.trans_eq (add_tsub_cancel_of_le hcb.le)
    have hTrans := WorkerC3.physicalMeasureTranslate c (MaximumContactTimes Z w ∩ Icc 0 r)
    change μ ((fun u : NNReal => c+u) '' (MaximumContactTimes Z w ∩ Icc 0 r)) =
      μ (MaximumContactTimes Z w ∩ Icc 0 r) at hTrans
    rw [← hTrans] at hPos'
    exact hPos'.trans_le (measure_mono hSub)
  exact hAll
