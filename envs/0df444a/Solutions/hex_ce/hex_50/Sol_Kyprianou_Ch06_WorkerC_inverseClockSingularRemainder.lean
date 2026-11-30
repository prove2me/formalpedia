-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseClockSingularRemainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:39:41.329963+00:00
-- url     : https://prove2.me/submissions/ea215308-0b0b-42f6-85a0-19716647053a

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On a bounded local-time interval the noncontact occupation pushes
forward to a finite singular measure. Its interval mass is the
chronological inverse increment minus the proportional contact time. -/
theorem solution (f R : NNReal → NNReal) (C : Set NNReal)
    (hf : Measurable f) (hC : MeasurableSet C)
    (hcount : (f '' Cᶜ).Countable)
    (H a : NNReal) (hR : MonotoneOn R (Icc 0 H))
    (hcut : ∀ s ≤ H, {t | s < f t} = Ioi (R s))
    (hOcc : ∀ s ≤ H,
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
        (C ∩ Icc 0 (R s))).toReal = (a : Real)*(s : Real)) :
    ∃ mu : Measure Real, IsFiniteMeasure mu ∧ mu ⟂ₘ (volume : Measure Real) ∧
      ∀ u v : NNReal, u ≤ v → v ≤ H →
        (mu (Ioc (u : Real) (v : Real))).toReal =
          (R v : Real)-(R u : Real)-(a : Real)*((v : Real)-(u : Real)) := by
  classical
  let V := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  let W := V.restrict (Icc 0 (R H) ∩ Cᶜ)
  have hW : IsFiniteMeasure W := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    apply lt_of_le_of_lt (measure_mono inter_subset_left)
    rw [(Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval 0 (R H) zero_le).1]
    exact ENNReal.ofReal_lt_top
  letI := hW
  let g : NNReal → Real := fun t => (f t : Real)
  have hg : Measurable g := by fun_prop
  let mu := W.map g
  have hmu : IsFiniteMeasure mu := Measure.isFiniteMeasure_map W g
  letI := hmu
  let D : Set Real := (fun x : NNReal => (x : Real)) '' (f '' Cᶜ)
  have hD : D.Countable := hcount.image _
  have hDm : MeasurableSet D := hD.measurableSet
  have hnull : mu Dᶜ = 0 := by
    rw [Measure.map_apply hg hDm.compl,Measure.restrict_apply (hg hDm.compl)]
    have he : g ⁻¹' Dᶜ ∩ (Icc 0 (R H) ∩ Cᶜ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,_,htc⟩
      exact ht ⟨f t,⟨t,htc,rfl⟩,rfl⟩
    rw [he,measure_empty]
  refine ⟨mu,hmu,?_,?_⟩
  · exact ⟨Dᶜ,hDm.compl,hnull,by simpa using hD.measure_zero (μ := (volume : Measure Real))⟩
  · intro u v huv hv
    have hu := huv.trans hv
    have hruv : R u ≤ R v := hR ⟨zero_le,hu⟩ ⟨zero_le,hv⟩ huv
    have hrvH : R v ≤ R H := hR ⟨zero_le,hv⟩ ⟨zero_le,le_rfl⟩ hv
    have hpre : g ⁻¹' Ioc (u : Real) (v : Real) = Ioc (R u) (R v) := by
      ext t
      have h1 : u < f t ↔ R u < t := by
        change t ∈ {t | u < f t} ↔ t ∈ Ioi (R u)
        rw [hcut u hu]
      have h2 : v < f t ↔ R v < t := by
        change t ∈ {t | v < f t} ↔ t ∈ Ioi (R v)
        rw [hcut v hv]
      change ((u : Real) < (f t : Real) ∧ (f t : Real) ≤ (v : Real)) ↔ _
      rw [NNReal.coe_lt_coe,NNReal.coe_le_coe,← not_lt, h1,h2,not_lt]
      rfl
    have hmass : mu (Ioc (u : Real) (v : Real)) = V (Ioc (R u) (R v) ∩ Cᶜ) := by
      rw [Measure.map_apply hg measurableSet_Ioc,Measure.restrict_apply (hg measurableSet_Ioc),hpre]
      congr 1
      ext t
      simp only [mem_inter_iff,mem_Ioc,mem_Icc,mem_compl_iff]
      constructor
      · rintro ⟨h,_,hc⟩
        exact ⟨h,hc⟩
      · rintro ⟨h,hc⟩
        exact ⟨h,⟨zero_le,h.2.trans hrvH⟩,hc⟩
    have hfin (s : NNReal) : V (Icc 0 s) ≠ ⊤ := by
      rw [(Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval 0 s zero_le).1]
      exact ENNReal.ofReal_ne_top
    have hsmall : V (C ∩ Icc 0 (R u)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin _) (measure_mono inter_subset_right)
    have hmid : V (C ∩ Ioc (R u) (R v)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin _) (measure_mono (by
        intro t ht; exact ⟨zero_le,ht.2.2⟩))
    have hrest : V (Ioc (R u) (R v) ∩ Cᶜ) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin _) (measure_mono (by
        intro t ht; exact ⟨zero_le,ht.1.2⟩))
    have hsplit : C ∩ Icc 0 (R v) = (C ∩ Icc 0 (R u)) ∪ (C ∩ Ioc (R u) (R v)) := by
      ext t
      simp only [mem_inter_iff,mem_Icc,mem_Ioc,mem_union,zero_le,true_and]
      constructor
      · rintro ⟨hc,hv'⟩
        by_cases ht : t ≤ R u
        · exact Or.inl ⟨hc,ht⟩
        · exact Or.inr ⟨hc,lt_of_not_ge ht,hv'⟩
      · rintro (⟨hc,ht⟩ | ⟨hc,_,ht⟩)
        · exact ⟨hc,ht.trans hruv⟩
        · exact ⟨hc,ht⟩
    have hdis : Disjoint (C ∩ Icc 0 (R u)) (C ∩ Ioc (R u) (R v)) := by
      apply disjoint_left.mpr
      intro t ht ht'
      exact (not_lt_of_ge ht.2.2) ht'.2.1
    have hcontact : (V (C ∩ Ioc (R u) (R v))).toReal =
        (a : Real)*((v : Real)-(u : Real)) := by
      have hh := hOcc v hv
      change (V (C ∩ Icc 0 (R v))).toReal = _ at hh
      rw [hsplit,measure_union hdis (hC.inter measurableSet_Ioc),ENNReal.toReal_add hsmall hmid] at hh
      have hh' := hOcc u hu
      change (V (C ∩ Icc 0 (R u))).toReal = _ at hh'
      linarith
    have hsplit2 : Ioc (R u) (R v) = (C ∩ Ioc (R u) (R v)) ∪ (Ioc (R u) (R v) ∩ Cᶜ) := by
      ext t
      by_cases hc : t ∈ C <;> simp [hc]
    have hdis2 : Disjoint (C ∩ Ioc (R u) (R v)) (Ioc (R u) (R v) ∩ Cᶜ) := by
      apply disjoint_left.mpr
      intro t ht ht'
      exact ht'.2 ht.1
    have hh := (Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval (R u) (R v) hruv).2
    change V (Ioc (R u) (R v)) = _ at hh
    rw [hsplit2,measure_union hdis2 (measurableSet_Ioc.inter hC.compl)] at hh
    have he := congrArg ENNReal.toReal hh
    rw [ENNReal.toReal_add hmid hrest,ENNReal.toReal_ofReal (by exact_mod_cast sub_nonneg.mpr (show (R u : Real) ≤ R v from by exact_mod_cast hruv)),hcontact] at he
    rw [hmass]
    linarith
