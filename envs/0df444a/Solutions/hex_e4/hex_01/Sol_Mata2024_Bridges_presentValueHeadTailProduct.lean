-- Prove2me | solution 1 for Mata2024.Bridges.presentValueHeadTailProduct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:34:27.305487+00:00
-- url     : https://prove2.me/submissions/b1c9dcc9-65de-4daf-af49-b9d998320c1d

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω → A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (C W : A → ℝ≥0∞) (Y : A → ℝ) (V : ℝ×U → ℝ≥0∞)
    (hC : Measurable C) (hW : Measurable W) (hY : Measurable Y) (hV : Measurable V) :
    (∫⁻ ω in T,C (X ω).1+W (X ω).1 * V (Y (X ω).1,(X ω).2) ∂P) =
      (∫⁻ a,C a*(ν univ) ∂μ) + ∫⁻ a,W a*(∫⁻ u,V (Y a,u) ∂ν) ∂μ := by
  have hf : Measurable fun x : A × U => C x.1 + W x.1 * V (Y x.1, x.2) :=
    (hC.comp measurable_fst).add ((hW.comp measurable_fst).mul
      (hV.comp (((hY.comp measurable_fst)).prodMk measurable_snd)))
  have h1 : (∫⁻ ω in T,C (X ω).1+W (X ω).1 * V (Y (X ω).1,(X ω).2) ∂P) =
      ∫⁻ x, C x.1 + W x.1 * V (Y x.1, x.2) ∂(μ.prod ν) := by
    rw [← hLaw, lintegral_map hf hX]
  rw [h1]
  rw [lintegral_prod _ hf.aemeasurable]
  have : ∀ a, (∫⁻ u, C a + W a * V (Y a, u) ∂ν) = C a * ν univ + W a * ∫⁻ u, V (Y a,u) ∂ν := by
    intro a
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul]
    exact hV.comp (measurable_const.prodMk measurable_id)
  simp_rw [this]
  rw [lintegral_add_left]
  exact hC.mul measurable_const
