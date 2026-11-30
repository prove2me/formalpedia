-- Prove2me | solution 2 for MeasureTheory.MemLp.enorm_ae_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-30T09:02:50.234167+00:00
-- url     : https://prove2.me/submissions/95c54e49-4931-45ea-8b15-2f59000db7c7

import Mathlib

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

set_option autoImplicit false

theorem solution [TopologicalSpace E] [ContinuousENorm E]
    {f : Ω → E} {p : ℝ≥0∞} (hlp : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ := by
  have hInt : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_ne_zero hp_ne_top).mp hlp.eLpNorm_lt_top
  have hr : 0 < p.toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨bot_lt_iff_ne_bot.mpr hp_ne_zero, lt_top_iff_ne_top.mpr hp_ne_top⟩
  have hE : AEMeasurable (fun x => ‖f x‖ₑ) μ := hlp.aestronglyMeasurable.enorm
  have hEr : AEMeasurable (fun x => ‖f x‖ₑ ^ p.toReal) μ := hE.pow_const p.toReal
  have h2 : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p.toReal < ⊤ := MeasureTheory.ae_lt_top' hEr hInt.ne
  filter_upwards [h2] with x hx
  rwa [ENNReal.rpow_lt_top_iff_of_pos hr] at hx

