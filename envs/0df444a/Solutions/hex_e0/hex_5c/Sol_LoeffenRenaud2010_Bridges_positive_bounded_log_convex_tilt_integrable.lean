-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:09:55.412047+00:00
-- url     : https://prove2.me/submissions/1ccd96c8-c6d0-4bf7-841b-4081904220b9

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Filter
set_option autoImplicit false

theorem solution (f : ℝ → ℝ)
    (hpos : ∀ x > 0, 0 ≤ f x) (hBound : ∃ B, ∀ x > 0, f x ≤ B)
    (hLC : LoeffenRenaud2010.LogConvex f) :
    Measurable (fun x : ℝ => if 0 < x then f x else 0) ∧
      ∀ θ > 0, IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi 0) := by
  have hC : ContinuousOn f (Ioi 0) := by
    rcases hLC with h | ⟨hp,hlog⟩
    · exact continuousOn_const.congr (fun _ hx => h _ hx)
    · apply (Real.continuous_exp.comp_continuousOn (hlog.continuousOn isOpen_Ioi)).congr
      intro x hx
      exact (Real.exp_log (hp x hx)).symm
  have hMeas : Measurable ((Ioi (0 : ℝ)).indicator f) :=
    hC.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine ⟨hMeas,?_⟩
  intro θ hθ
  obtain ⟨C,hC⟩ := hBound
  let r (x : ℝ) := Real.exp (-θ*x)
  have hr : IntegrableOn r (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
  have hmr : Measurable r := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id) : Continuous r).measurable
  have hfm : AEStronglyMeasurable (fun x => r x*f x) (volume.restrict (Ioi 0)) := by
    apply (hmr.mul hMeas).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [Set.indicator_of_mem hx]
  refine (hr.const_mul C).mono' hfm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hpos x hx)),mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x hx) (Real.exp_nonneg _)
