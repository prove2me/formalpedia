-- Prove2me | solution 1 for integral_fderiv_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:26.697023+00:00
-- url     : https://prove2.me/submissions/c71109bc-5138-4e91-8e54-967715bf72af

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (v : ℂ) : ∫ x, fderiv ℝ g x v = 0 := by
  have hd : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ g x v :=
    (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : ℂ →L[ℝ] ℝ => T v) (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
    (fun x _ => differentiableAt_const (c := (1 : ℝ)))
    (fun x _ => (hg.differentiable (by norm_num)).differentiableAt)
  simpa using h
