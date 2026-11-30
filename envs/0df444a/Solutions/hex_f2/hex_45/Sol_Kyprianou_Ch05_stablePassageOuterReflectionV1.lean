-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageOuterReflectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:58:40.237826+00:00
-- url     : https://prove2.me/submissions/537c53dc-86ac-468c-bf6e-865b11948f40

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Reflect the pre-passage integral to undershoot coordinates. -/
theorem solution (f I : Real → ENNReal) (hf : Measurable f) (hI : Measurable I)
    (x : Real) (B : Set Real) (hB : MeasurableSet B) (hBs : B ⊆ Ioc 0 x) :
    (∫⁻ v in Icc (0 : Real) x, (if x-v ∈ B then I (x-v) else 0)
      ∂((volume.restrict (Ioi 0)).withDensity f)) =
      ∫⁻ y in B, f (x-y) * I y ∂volume := by
  classical
  let C := (fun v : Real => x-v) ⁻¹' B
  have hC : MeasurableSet C := hB.preimage (by fun_prop)
  have hCI : C ⊆ Icc 0 x := by
    intro v hv
    have h := hBs hv
    exact ⟨by linarith [h.2], (sub_pos.mp h.1).le⟩
  have hJ : Measurable (fun v : Real => if x-v ∈ B then I (x-v) else 0) :=
    Measurable.indicator (hI.comp (by fun_prop)) hC
  have he : Icc (0 : Real) x ∩ Ioi 0 = Ioc 0 x := by
    ext v
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    he, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    lintegral_withDensity_eq_lintegral_mul _ hf hJ]
  calc
    _ = ∫⁻ v in Icc (0 : Real) x, C.indicator (fun z => f z * I (x-z)) v ∂volume := by
      apply lintegral_congr
      intro v
      by_cases hv : x-v ∈ B <;> simp [C, Pi.mul_apply, hv]
    _ = ∫⁻ v in C, f v * I (x-v) ∂volume := by
      rw [setLIntegral_indicator hC, inter_eq_left.mpr hCI]
    _ = _ := by
      have hp := Measure.measurePreserving_sub_left (volume : Measure Real) x
      rw [← hp.setLIntegral_comp_preimage hB
        (show Measurable (fun y : Real => f (x-y) * I y) by fun_prop)]
      apply lintegral_congr
      intro v
      rw [show x-(x-v)=v by ring]
