-- Prove2me | solution 1 for Mata2024.Bridges.finiteConditionedCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:19.949989+00:00
-- url     : https://prove2.me/submissions/80849afc-2305-416b-a900-ee0365536dcc

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω→A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (w : A→ℝ≥0∞) (hw : Measurable w) (hW : ∀ a, 0 < w a)
    (F : A×U→ℝ≥0∞) (hF : Measurable F)
    (h : (∫⁻ ω in T,w (X ω).1*F (X ω) ∂P) < ⊤) :
    ∀ᵐ a ∂μ, (∫⁻ u,F (a,u) ∂ν) < ⊤ := by
  let G (z : A×U) := w z.1*F z
  have hmG : Measurable G := (hw.comp measurable_fst).mul hF
  let H (a : A) := ∫⁻ u,F (a,u) ∂ν
  have hmH : Measurable H := hF.lintegral_prod_right'
  have e (a : A) : (∫⁻ u,G (a,u) ∂ν) = w a * H a := by
    have hm : Measurable (fun u : U => F (a,u)) := hF.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ u,w a*F (a,u) ∂ν) = w a*(∫⁻ u,F (a,u) ∂ν)
    exact lintegral_const_mul _ hm
  change (∫⁻ ω,G (X ω) ∂P.restrict T) < ⊤ at h
  rw [← lintegral_map hmG hX,hLaw,lintegral_prod _ hmG.aemeasurable] at h
  simp_rw [e] at h
  filter_upwards [ae_lt_top (hw.mul hmH) h.ne] with a ha
  change H a < ⊤
  by_contra! h'
  have he : H a = ⊤ := top_le_iff.mp h'
  change w a*H a < ⊤ at ha
  rw [he,ENNReal.mul_top (hW a).ne'] at ha
  exact lt_irrefl _ ha
