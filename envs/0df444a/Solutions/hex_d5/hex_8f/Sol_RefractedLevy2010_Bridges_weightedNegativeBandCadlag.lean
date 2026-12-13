-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weightedNegativeBandCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:31.786271+00:00
-- url     : https://prove2.me/submissions/04cc0daa-1818-467a-8a19-f4e04b59a240

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Theorems.hex_e6.hex_fd.Thm_RefractedLevy2010_Bridges_locallyFiniteCountingPathCadlag

open MeasureTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped ENNReal Topology
noncomputable section

theorem solution (M : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hAn : A ⊆ Icc (-1:ℝ) 0) (hM : ∀ t : ℝ,M (Ioc 0 t ×ˢ A)<⊤) :
    let f (t : ℝ) := ∫ z in Ioc 0 t ×ˢ A,z.2 ∂M
    IsCadlag f ∧ Monotone (fun t => -f t) ∧ f 0=0 := by
  intro f
  let D (z : ℝ × ℝ) := ENNReal.ofReal (-z.2)
  let R := M.restrict (univ ×ˢ A)
  let H := (R.withDensity D).map Prod.fst
  have hmD : Measurable D := measurable_snd.neg.ennreal_ofReal
  have hR (t : ℝ) : H (Ioc 0 t) = ∫⁻ z in Ioc 0 t ×ˢ A,D z ∂M := by
    rw [Measure.map_apply measurable_fst measurableSet_Ioc,withDensity_apply _
      (measurableSet_Ioc.preimage measurable_fst)]
    change (∫⁻ z in Prod.fst ⁻¹' Ioc (0:ℝ) t,D z ∂ R)=_
    simp only [R,Measure.restrict_restrict (measurableSet_Ioc.preimage measurable_fst)]
    have hs : Prod.fst ⁻¹' Ioc (0:ℝ) t ∩ (univ : Set ℝ) ×ˢ A = Ioc (0:ℝ) t ×ˢ A := by
      ext z
      simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,true_and]
    rw [hs]
  have hFin (t : ℝ) : H (Ioc 0 t) < ⊤ := by
    rw [hR]
    refine (lintegral_mono_ae (g := fun _ => (1:ℝ≥0∞)) ?_).trans_lt ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA) (μ := M)]
        with z hz
      exact ENNReal.ofReal_le_one.mpr (by linarith [(hAn hz.2).1])
    · rw [setLIntegral_const,one_mul]; exact hM t
  have hE (t : ℝ) : (H (Ioc 0 t)).toReal = -f t := by
    rw [hR]
    let N := M.restrict (Ioc (0:ℝ) t ×ˢ A)
    haveI : IsFiniteMeasure N := ⟨by rw [Measure.restrict_apply_univ]; exact hM t⟩
    have hI : Integrable (fun z : ℝ × ℝ => -z.2) N := by
      apply (integrable_const (1:ℝ)).mono measurable_snd.neg.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA) (μ := M)] with z hz
      obtain ⟨h₁,h₂⟩ := hAn hz.2
      change ‖-z.2‖ ≤ ‖(1:ℝ)‖
      simp only [Real.norm_eq_abs,abs_neg,abs_one]
      exact abs_le.mpr ⟨h₁,h₂.trans zero_le_one⟩
    have hn : 0 ≤ᵐ[N] fun z : ℝ × ℝ => -z.2 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA) (μ := M)]
        with z hz using neg_nonneg.mpr (hAn hz.2).2
    change (∫⁻ z,D z ∂N).toReal = -f t
    rw [← ofReal_integral_eq_lintegral_ofReal hI hn,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
    exact integral_neg (fun z : ℝ × ℝ => z.2)
  have hF : f = fun t => -(H (Ioc 0 t)).toReal := by
    funext t
    rw [hE,neg_neg]
  have hCAD := RefractedLevy2010.Bridges.locallyFiniteCountingPathCadlag H hFin
  rw [hF]
  refine ⟨⟨fun t ht => (hCAD.1 t ht).neg,?_⟩,?_,by simp⟩
  · intro t ht
    obtain ⟨l,hl⟩ := hCAD.2 t ht
    exact ⟨-l,hl.neg⟩
  · simpa only [neg_neg] using (show Monotone (fun t => (H (Ioc 0 t)).toReal) from
      fun a b hab => ENNReal.toReal_mono (hFin b).ne (measure_mono (Ioc_subset_Ioc_right hab)))
