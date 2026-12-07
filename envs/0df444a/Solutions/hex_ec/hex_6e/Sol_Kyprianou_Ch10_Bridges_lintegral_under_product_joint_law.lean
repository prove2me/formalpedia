-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.lintegral_under_product_joint_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:30:16.6167+00:00
-- url     : https://prove2.me/submissions/c1a4cff9-2090-4d37-b1c9-37556a7fc023

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem solution {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → A) (V W : Ω → B)
    (hH : Measurable H) (hV : Measurable V) (hW : Measurable W)
    (h : μ.map (fun w => (H w,V w)) = (μ.map H).prod (μ.map W))
    (f : A × B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (H w,V w) ∂μ) =
      ∫⁻ w, ∫⁻ v, f (H w,W v) ∂μ ∂μ := by
  letI : IsProbabilityMeasure (μ.map H) := Measure.isProbabilityMeasure_map hH.aemeasurable
  letI : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  calc
    (∫⁻ w, f (H w,V w) ∂μ) = ∫⁻ p, f p ∂μ.map (fun w => (H w,V w)) :=
      (lintegral_map hf (hH.prodMk hV)).symm
    _ = ∫⁻ a, ∫⁻ b, f (a,b) ∂μ.map W ∂μ.map H := by
      rw [h,lintegral_prod _ hf.aemeasurable]
    _ = ∫⁻ w, ∫⁻ v, f (H w,W v) ∂μ ∂μ := by
      rw [lintegral_map (hf.lintegral_prod_right' (ν := μ.map W)) hH]
      apply lintegral_congr
      intro w
      exact lintegral_map (hf.comp measurable_prodMk_left) hW
