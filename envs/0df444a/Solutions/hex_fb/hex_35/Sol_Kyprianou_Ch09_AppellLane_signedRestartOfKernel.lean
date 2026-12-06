-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.signedRestartOfKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:39:26.1415+00:00
-- url     : https://prove2.me/submissions/7ce5dd40-e87d-49e9-b9f7-d680b948363a

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal

/-- An identity of weighted nonnegative-test integrals gives the corresponding
signed integral identity whenever the left-hand payoff is integrable. -/
theorem solution {J A E : Type*} [MeasurableSpace J] [MeasurableSpace A] [MeasurableSpace E]
    (ρ : Measure J) (μ : Measure A) [SFinite μ] (ν : Measure E) [SFinite ν]
    (d : A → ℝ≥0∞) (hd : Measurable d) (hdf : ∀ᵐ u ∂μ, d u < ⊤)
    (a : J → ℝ) (ha : Integrable a ρ)
    (G : A × E → ℝ) (hG : Measurable G)
    (hK : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      (∫⁻ w, φ (a w) ∂ρ) =
        ∫⁻ u, d u * (∫⁻ v, φ (G (u,v)) ∂ν) ∂μ) :
    (∫ w, a w ∂ρ) = ∫ u, (d u).toReal * (∫ v, G (u,v) ∂ν) ∂μ := by
  let W := μ.withDensity d
  letI : SFinite W := Measure.withDensity.instSFinite
  have hLaw : ρ.map a = (W.prod ν).map G := by
    apply Measure.ext
    intro s hs
    let φ : ℝ → ℝ≥0∞ := s.indicator 1
    have hφ : Measurable φ := measurable_const.indicator hs
    rw [← lintegral_indicator_one (μ := ρ.map a) hs,
      ← lintegral_indicator_one (μ := (W.prod ν).map G) hs]
    change (∫⁻ y, φ y ∂(ρ.map a)) = ∫⁻ y, φ y ∂((W.prod ν).map G)
    rw [lintegral_map' hφ.aemeasurable ha.aemeasurable, lintegral_map hφ hG, hK φ hφ]
    apply Eq.symm
    change (∫⁻ p, (φ ∘ G) p ∂(W.prod ν)) =
      ∫⁻ u, d u * (∫⁻ v, φ (G (u,v)) ∂ν) ∂μ
    rw [lintegral_prod _ (hφ.comp hG).aemeasurable]
    exact lintegral_withDensity_eq_lintegral_mul μ hd (hφ.comp hG).lintegral_prod_right' 
  have ha' : Integrable (fun x : ℝ => x) (ρ.map a) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable ha.aemeasurable).mpr ha
  have hGInt : Integrable G (W.prod ν) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hG.aemeasurable).mp (by rw [← hLaw]; exact ha')
  calc
    (∫ w, a w ∂ρ) = ∫ y : ℝ, y ∂(ρ.map a) := (integral_map ha.aemeasurable
      measurable_id.aestronglyMeasurable).symm
    _ = ∫ y : ℝ, y ∂((W.prod ν).map G) := by rw [hLaw]
    _ = ∫ p, G p ∂(W.prod ν) := integral_map hG.aemeasurable measurable_id.aestronglyMeasurable
    _ = ∫ u, ∫ v, G (u,v) ∂ν ∂W := integral_prod _ hGInt
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul hd hdf]
      rfl
