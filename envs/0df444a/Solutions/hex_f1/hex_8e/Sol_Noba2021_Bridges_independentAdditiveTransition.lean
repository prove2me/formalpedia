-- Prove2me | solution 1 for Noba2021.Bridges.independentAdditiveTransition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:30:24.53947+00:00
-- url     : https://prove2.me/submissions/2896aa19-105f-44a5-81c7-5d7bc3ab1cf2

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U Z : Ω → ℝ) (hU : Measurable U) (hZ : Measurable Z)
    (hUI : Integrable U P) (hZI : Integrable Z P) (hind : IndepFun U Z P)
    (f : ℝ → ℝ) (hf : Measurable f) (C K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ x, |f x| ≤ C+K*|x|) :
    (∫ ω, f (U ω+Z ω) ∂P) =
      ∫ ω, (∫ z, f (U ω+Z z) ∂P) ∂P := by
  let μ := P.map U
  let ν := P.map Z
  let Q (p : ℝ × ℝ) := f (p.1+p.2)
  have hmQ : Measurable Q := hf.comp (measurable_fst.add measurable_snd)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hU.aemeasurable
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hμ : Integrable (fun x : ℝ => x) μ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hU.aemeasurable).mpr hUI
  have hν : Integrable (fun x : ℝ => x) ν :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable).mpr hZI
  have hIQ : Integrable Q (μ.prod ν) := by
    refine ((integrable_const C).add (((hμ.abs.comp_fst ν).add (hν.abs.comp_snd μ)).const_mul K)).mono'
      hmQ.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p => by
      change ‖f (p.1+p.2)‖ ≤ C+K*(|p.1|+|p.2|)
      rw [Real.norm_eq_abs]
      exact (hg _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le ..) hK)))
  have hEq : P.map (fun ω => (U ω,Z ω)) = μ.prod ν :=
    hind.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable
  have hM : AEStronglyMeasurable (fun x => ∫ y, Q (x,y) ∂ν) μ :=
    hIQ.integral_prod_left.aestronglyMeasurable
  calc
    _ = ∫ p, Q p ∂(P.map (fun ω => (U ω,Z ω))) :=
      (integral_map (hU.prodMk hZ).aemeasurable hmQ.aestronglyMeasurable).symm
    _ = ∫ p, Q p ∂(μ.prod ν) := by rw [hEq]
    _ = ∫ z, ∫ y, Q (z,y) ∂ν ∂μ := integral_prod _ hIQ
    _ = ∫ ω, ∫ y, Q (U ω,y) ∂ν ∂P := integral_map hU.aemeasurable hM
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun ω => ?_)
      exact integral_map hZ.aemeasurable ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
