-- Prove2me | solution 1 for continuous_dAng
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:29.247266+00:00
-- url     : https://prove2.me/submissions/d5f46f5c-6adc-4e6e-b53d-17412ad25422

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Continuous (dAng F r) := by
  have hdF : ContinuousOn (deriv F) U := (hF.deriv hU).continuousOn
  have hc' : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  unfold dAng
  exact (continuous_const.mul (by fun_prop)).mul (hdF.comp_continuous hc' fun θ => hDU (by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr.1, hr.2]))
