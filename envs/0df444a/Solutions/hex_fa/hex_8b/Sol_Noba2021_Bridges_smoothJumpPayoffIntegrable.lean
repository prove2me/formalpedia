-- Prove2me | solution 1 for Noba2021.Bridges.smoothJumpPayoffIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:24:27.643296+00:00
-- url     : https://prove2.me/submissions/3b71c924-933d-4d7d-897b-9da414d4209f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} ν)
    (w d : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (C : ℝ)
    (hT : ∀ x z, |w (x+z)-w x-d x*z| ≤ C*z^2) :
    ∀ x, Integrable (jumpIntegrand w d x) ν := by
  intro x
  let S := {z : ℝ | |z|<1}
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hS : Integrable (fun z : ℝ => z^2) (ν.restrict S) :=
    (Noba2021.Bridges.restrictedLevyMeasureCutoff ν hν 1 le_rfl).2.2
  have hJ : Measurable (jumpIntegrand w d x) := by
    have H := hw.continuous.measurable.comp (measurable_const.add measurable_id : Measurable (fun z : ℝ => x+z))
    unfold jumpIntegrand
    exact (H.sub measurable_const).sub (Measurable.ite hSm (measurable_const.mul measurable_id) measurable_const)
  have h₁ : IntegrableOn (jumpIntegrand w d x) S ν := by
    refine (hS.const_mul C).mono' hJ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with z hz
    change |z| < 1 at hz
    simpa [jumpIntegrand,hz,Real.norm_eq_abs] using hT x z
  have h₂ : IntegrableOn (jumpIntegrand w d x) Sᶜ ν := by
    have hC : Sᶜ = {z : ℝ | 1≤|z|} := by ext z; simp [S,not_lt]
    rw [← hC] at hBig
    refine (hBig.const_mul (L:ℝ)).mono' hJ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm.compl] with z hz
    have H := hw.norm_sub_le (x+z) x
    change ¬ |z| < 1 at hz
    simpa [Real.norm_eq_abs,jumpIntegrand,hz] using H
  have H := h₁.union h₂
  simpa only [union_compl_self,integrableOn_univ] using H
