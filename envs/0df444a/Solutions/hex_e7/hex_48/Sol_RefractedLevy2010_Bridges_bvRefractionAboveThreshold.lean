-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvRefractionAboveThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:35.820603+00:00
-- url     : https://prove2.me/submissions/fa53012b-adb5-41e8-8486-8f0aa53f4fc8

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f7.hex_9e.Thm_RefractedLevy2010_Bridges_bvDriverDerivative
import Theorems.hex_50.hex_80.Thm_RefractedLevy2010_Bridges_positiveDriftNoLevelOccupation

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ b) ∧
      (∀ t : ℝ≥0, x+X.X t ω-δ*(t : ℝ) ≤ U t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ lower U b ω → U t ω = x+X.X t ω-δ*(t : ℝ) := by
  filter_upwards [hU.2.2,Bridges.bvDriverDerivative X hBV] with ω he hD
  let f : ℝ → ℝ := fun s => if b < U s.toNNReal ω then 1 else 0
  let C : ℝ → ℝ := fun t => δ * ∫ s in (0 : ℝ)..t, f s
  let F : ℝ → ℝ := fun t => x+X.X t.toNNReal ω
  have hfm : Measurable f := measurable_const.ite (measurableSet_lt measurable_const
    (hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const))) measurable_const
  have hfi (s t : ℝ) : IntervalIntegrable f volume s t :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hfm.aestronglyMeasurable
      (Eventually.of_forall fun u => by dsimp [f]; split <;> norm_num)
  have hUC (s : ℝ) (hs : 0 ≤ s) : U s.toNNReal ω = F s-C s := by
    simpa only [F,C,f,Real.coe_toNNReal _ hs] using he s.toNNReal
  have hC (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : C t-C s ≤ δ*(t-s) := by
    dsimp [C]
    rw [← mul_sub,intervalIntegral.integral_interval_sub_left (hfi 0 t) (hfi 0 s)]
    apply mul_le_mul_of_nonneg_left _ hδ.1.le
    calc
      (∫ u in s..t, f u) ≤ ∫ _u in s..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hst (hfi _ _) intervalIntegrable_const
          (fun _ _ => by dsimp [f]; split <;> norm_num)
      _ = t-s := by simp
  have hNo : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ b := by
    have hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F X.drift t :=
      hD.mono fun t ht => ht.const_add x
    filter_upwards [Bridges.positiveDriftNoLevelOccupation F C X.drift δ b
      (hδ.2 hBV) hC hF,ae_restrict_mem measurableSet_Ioi] with s hs hs0
    rwa [hUC s (mem_Ioi.mp hs0).le]
  refine ⟨hNo,?_,?_⟩
  · intro t
    rw [he t]
    apply sub_le_sub_left
    simpa only [C,f,intervalIntegral.integral_same,mul_zero,sub_zero] using
      hC 0 t le_rfl t.coe_nonneg
  · intro t ht
    have hI : (∫ s in (0 : ℝ)..(t : ℝ), f s) = t := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (t : ℝ))), f s = 1 := by
        have hNo' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) (t : ℝ) ⊆ _)
          le_rfl) hNo
        filter_upwards [hNo',ae_restrict_mem measurableSet_Ioo] with s hns hs
        have hst : s.toNNReal < t := by
          exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by
            simpa [Real.coe_toNNReal s hs.1.le] using hs.2)
        have hnn : b ≤ U s.toNNReal ω := by
          by_contra! h
          have hc : lower U b ω ≤ (s.toNNReal : ℝ≥0∞) :=
            (iInf_le _ s.toNNReal).trans (iInf_le _ ⟨Real.toNNReal_pos.mpr hs.1,h⟩)
          exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hst)) (ht.trans hc)
        simp [f,lt_of_le_of_ne hnn (Ne.symm hns)]
      rw [integral_congr_ae hae,integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg,smul_eq_mul,mul_one]
    simpa only [f,hI] using he t
