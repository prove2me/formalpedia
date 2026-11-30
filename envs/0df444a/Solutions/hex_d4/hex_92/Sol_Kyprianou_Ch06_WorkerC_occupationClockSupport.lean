-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.occupationClockSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:20:58.82972+00:00
-- url     : https://prove2.me/submissions/1a8c8826-5240-4007-a0fd-782314ecb020

import Theorems.hex_92.hex_04.Thm_Kyprianou_Ch06_WorkerC_occupationStieltjesMeasure
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_bc.hex_a0.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAllContactWindows
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Under lower irregularity, physical maximum occupation has exactly
the required maximum-contact support and is nontrivial. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0))
    (A : NNReal → Omega → NNReal)
    (hA : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ Continuous (fun t => A t w))
    (hOcc : ∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    (∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X A w) ∧
      (∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → 0 < A t w) := by
  classical
  let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hsingle (a : NNReal) : mu {a} = 0 := by
    have he : Real.toNNReal ⁻¹' ({a} : Set NNReal) ∩ Ici (0 : Real) = {(a : Real)} := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_Ici]
      constructor
      · rintro ⟨hx,h0⟩
        have h := congrArg (fun y : NNReal => (y : Real)) hx
        simpa [Real.coe_toNNReal x h0] using h
      · intro hx
        subst x
        exact ⟨Real.toNNReal_coe,NNReal.coe_nonneg a⟩
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _)),he]
    exact measure_singleton _
  letI : NullSingletonClass mu := ⟨hsingle⟩
  obtain ⟨D,hD,hDE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  have hWin := Kyprianou.Ch06.WorkerC3.positiveOccupationAllContactWindows P X hX hirr
  have hPos := Kyprianou.Ch06.WorkerC3.negativeIrregularPositiveOccupationEveryHorizon P X hX hirr
  constructor
  · filter_upwards [hOcc,hDE,hWin,hPos] with w ho hd hw hp
    let C := MaximumContactTimes X w
    have hC : MeasurableSet C := by
      have he : C = (fun t : NNReal => (t,w)) ⁻¹' D := by
        ext t
        exact (hd t).symm
      rw [he]
      exact hD.preimage (measurable_id.prodMk measurable_const)
    obtain ⟨f,hf,hfM⟩ := Kyprianou.Ch06.WorkerC.occupationStieltjesMeasure mu C hC
      (fun t => A t w) (hA w).2.1 (hA w).2.2 (hA w).1 ho
    refine ⟨f,hf,?_⟩
    change (f.measure+ENNReal.ofReal (A 0 w : Real) • Measure.dirac 0).support = closure C
    rw [hfM]
    apply subset_antisymm (Measure.support_restrict_subset.trans inter_subset_left)
    apply closure_minimal _ (mu.restrict C).isClosed_support
    intro t ht
    apply (Measure.mem_support_iff_forall t).mpr
    intro U hU
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hU
      let b : NNReal := (e/2).toNNReal
      have hb : 0 < b := Real.toNNReal_pos.mpr (by positivity)
      have hsub : Icc (0 : NNReal) b ⊆ U := by
        intro s hs
        apply hball
        rw [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        have hh : (s : Real) ≤ (b : Real) := by exact_mod_cast hs.2
        rw [Real.coe_toNNReal _ (by positivity : 0 ≤ e/2)] at hh
        linarith
      have hpos : 0 < mu (C ∩ Icc 0 b) := hp b hb
      have hV : 0 < (mu.restrict C) (Icc 0 b) := by
        rw [Measure.restrict_apply measurableSet_Icc,inter_comm]
        exact hpos
      exact hV.trans_le (measure_mono hsub)
    · obtain ⟨a,b,hab,hsub⟩ := (mem_nhds_iff_exists_Ioo_subset'
        ⟨0,bot_lt_iff_ne_bot.mpr ht0⟩ ⟨t+1,by simp⟩).mp hU
      have hpos : 0 < mu (C ∩ Ioo a b) := hw a b ⟨t,hab,ht⟩
      have hV : 0 < (mu.restrict C) (Ioo a b) := by
        rw [Measure.restrict_apply measurableSet_Ioo,inter_comm]
        exact hpos
      exact hV.trans_le (measure_mono hsub)
  · filter_upwards [hOcc,hPos] with w ho hp t ht
    apply ENNReal.coe_pos.mp
    rw [ho]
    exact hp t ht
