-- Prove2me | solution 1 for Noba2021.Bridges.killedKernelConvolutionC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:56:34.987666+00:00
-- url     : https://prove2.me/submissions/6975d64f-c9d7-4ced-b121-205ab05b659e

import Theorems.hex_cc.hex_c2.Thm_Noba2021_Bridges_boundedConvolutionContinuity
import Theorems.hex_72.hex_ac.Thm_Noba2021_Bridges_integrateShiftedKernel
import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (f g W : ℝ → ℝ) (a : ℝ)
    (hf : Measurable f) (hfi : Integrable f) (hg : Measurable g)
    (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) (E : Set ℝ) (hE : E.Countable)
    (hgc : ∀ y ∉ E, ContinuousAt g y)
    (hW : ∀ x ∈ Ioo 0 a, ∀ y, g y ≠ 0 →
      W (x-y) = ∫ t in 0..x, f (t-y)) :
    ContDiffOn ℝ 1 (fun x => ∫ y : ℝ, g y * W (x-y)) (Ioo 0 a) := by
  let c (t : ℝ) := ∫ z : ℝ, f z * g (t-z)
  let F (x : ℝ) := ∫ t in 0..x, c t
  have hc : Continuous c :=
    Noba2021.Bridges.boundedConvolutionContinuity f g hfi hg C hC E hE hgc
  have hD (x : ℝ) : HasDerivAt F (c x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hF : ContDiffOn ℝ 1 F (Ioo 0 a) := by
    rw [show (1:ℕ∞ω) = 0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x _ => (hD x).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact hc.continuousOn.congr (fun x _ => (hD x).deriv)
  refine hF.congr (fun x hx => ?_)
  calc
    (∫ y : ℝ, g y * W (x-y)) = ∫ y : ℝ, g y * (∫ t in 0..x, f (t-y)) := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun y => ?_)
      by_cases hy : g y = 0
      · simp only [hy,zero_mul]
      · change g y*W (x-y) = g y*(∫ t in 0..x, f (t-y))
        rw [hW x hx y hy]
    _ = F x := Noba2021.Bridges.integrateShiftedKernel f g hf hfi hg C hC x hx.1.le
