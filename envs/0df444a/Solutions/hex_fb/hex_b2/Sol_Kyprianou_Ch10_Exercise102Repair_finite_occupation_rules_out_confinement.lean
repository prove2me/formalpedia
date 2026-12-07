-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.finite_occupation_rules_out_confinement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:17:26.482836+00:00
-- url     : https://prove2.me/submissions/c275212a-d9f7-4e98-83ae-ad02abe852a1

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ℝ → Ω → ℝ) (B : Set ℝ)
    (h : (∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ B}) < ⊤) :
    Q {w | ∀ t : ℝ, 0 ≤ t → Z t w ∈ B} = 0 := by
  let E := {w | ∀ t : ℝ, 0 ≤ t → Z t w ∈ B}
  by_contra hn
  have hle : (∫⁻ _ in Ici (0 : ℝ), Q E) ≤
      ∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ B} := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    apply measure_mono
    exact fun w hw => hw t ht
  have hInf : (∫⁻ _ in Ici (0 : ℝ), Q E) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici]
    exact ENNReal.mul_top hn
  exact h.not_ge (hInf ▸ hle)
