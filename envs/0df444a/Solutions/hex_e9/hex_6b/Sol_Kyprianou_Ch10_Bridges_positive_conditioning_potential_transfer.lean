-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.positive_conditioning_potential_transfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:33.306145+00:00
-- url     : https://prove2.me/submissions/df3c357b-6feb-4e91-b087-1702a6d15260

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal

theorem solution {I Ω S : Type} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace S]
    (M : Measure I) [SFinite M] (P : Measure Ω) [SFinite P]
    (v : I × Ω → S) (hv : Measurable v)
    (D : Set (I × Ω)) (hD : MeasurableSet D)
    (ν : Measure S)
    (hν : ∀ A : Set S, MeasurableSet A →
      (∫⁻ t, (P.restrict {w | (t,w) ∈ D}) ((v ∘ (fun w => (t,w))) ⁻¹' A) ∂M) = ν A)
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t, ∫⁻ w in {w | (t,w) ∈ D}, g (v (t,w)) ∂P ∂M) = ∫⁻ z, g z ∂ν := by
  have hMap : ((M.prod P).restrict D).map v = ν := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hv hA, Measure.restrict_apply (hv hA), Measure.prod_apply ((hv hA).inter hD)]
    refine (lintegral_congr fun t => ?_).trans (hν A hA)
    have hft : Measurable (fun w : Ω => (t,w)) := measurable_const.prodMk measurable_id
    have hpre : MeasurableSet ((v ∘ fun w : Ω => (t,w)) ⁻¹' A) := (hv.comp hft) hA
    rw [Measure.restrict_apply hpre]
    rfl
  have hInd : Measurable (D.indicator (g ∘ v)) := (hg.comp hv).indicator hD
  calc
    _ = ∫⁻ t, ∫⁻ w, D.indicator (g ∘ v) (t,w) ∂P ∂M := by
      apply lintegral_congr
      intro t
      have hft : Measurable (fun w : Ω => (t,w)) := measurable_const.prodMk measurable_id
      have hdT : MeasurableSet {w : Ω | (t,w) ∈ D} := hft hD
      rw [← lintegral_indicator hdT (fun w => g (v (t,w)))]
      apply lintegral_congr
      intro w
      by_cases hw : (t,w) ∈ D <;> simp [hw]
    _ = ∫⁻ z, D.indicator (g ∘ v) z ∂M.prod P :=
      lintegral_lintegral hInd.aemeasurable
    _ = ∫⁻ z in D, g (v z) ∂M.prod P := lintegral_indicator hD _
    _ = ∫⁻ z, g z ∂((M.prod P).restrict D).map v := (lintegral_map hg hv).symm
    _ = _ := by rw [hMap]
