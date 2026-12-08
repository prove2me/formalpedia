-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.convex_function_interior_bound_from_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:19:22.582612+00:00
-- url     : https://prove2.me/submissions/ec4501fa-d5dc-4d6d-afd5-100b2b889853

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory Filter
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (a b x r : ℝ)
    (hr : 0 < r) (ha : a ≤ x-r) (hb : x+r ≤ b)
    (hcv : ConvexOn ℝ (Icc a b) g) (hc : ContinuousOn g (Icc a b))
    (hpos : ∀ y ∈ Icc a b, 0 ≤ g y) :
    (2*r)*g x ≤ ∫ y in Icc a b, g y := by
  let t := Icc (x-r) (x+r)
  have ht : t ⊆ Icc a b := Icc_subset_Icc ha hb
  have hh : x-r < x+r := by linarith
  have hlen : x+r-(x-r) = 2*r := by ring
  have hμ : volume t = ENNReal.ofReal (2*r) := by
    simp [t,Real.volume_Icc,hlen]
  have hμ0 : volume t ≠ 0 := by rw [hμ]; exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hμf : volume t ≠ ⊤ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  have hMass : volume.real t = 2*r := by rw [measureReal_def,hμ,ENNReal.toReal_ofReal (by positivity)]
  have hid : IntegrableOn (fun y : ℝ => y) t := continuous_id.continuousOn.integrableOn_Icc
  have hgi : IntegrableOn g t := (hc.mono ht).integrableOn_Icc
  have hJ := hcv.map_set_average_le hc isClosed_Icc hμ0 hμf
    ((ae_restrict_mem (μ := volume) (s := t) measurableSet_Icc).mono (fun y hy => ht hy)) hid hgi
  have hMean : (⨍ y in t, y) = x := by
    rw [setAverage_eq,hMass]
    change (2*r)⁻¹ * (∫ y in Icc (x-r) (x+r), y) = x
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh.le,integral_id]
    field_simp [hr.ne']
    <;> ring
  have hJ' : g x ≤ (2*r)⁻¹ * ∫ y in t, g y := by
    change g (⨍ y in t, y) ≤ (⨍ y in t, g y) at hJ
    rw [hMean,setAverage_eq,hMass] at hJ
    exact hJ
  have hmon : (∫ y in t, g y) ≤ ∫ y in Icc a b, g y := by
    apply setIntegral_mono_set (hc.integrableOn_Icc) _ (Eventually.of_forall ht)
    exact (ae_restrict_mem (μ := volume) measurableSet_Icc).mono hpos
  have h2r : 0 < 2*r := by positivity
  calc
    _ ≤ ∫ y in t, g y := by
      have hh' := mul_le_mul_of_nonneg_left hJ' h2r.le
      simpa only [← mul_assoc,mul_inv_cancel₀ h2r.ne',one_mul] using hh'
    _ ≤ _ := hmon
