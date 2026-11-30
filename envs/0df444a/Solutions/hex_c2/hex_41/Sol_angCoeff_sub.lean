-- Prove2me | solution 1 for angCoeff_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:55.342484+00:00
-- url     : https://prove2.me/submissions/0f3af041-1682-4dab-87c7-2d0b7dc8ec20

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {R : ℝ} {f g : ℂ → ℂ} (hf : ContinuousOn f (ball 0 R))
    (hg : ContinuousOn g (ball 0 R)) (m : ℤ) {ρ : ℝ} (hρ : |ρ| < R) :
    angCoeff (fun z => f z - g z) m ρ = angCoeff f m ρ - angCoeff g m ρ := by
  unfold angCoeff
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub, mul_sub]
  · exact ((by fun_prop : Continuous fun θ : ℝ => cexp (-(m * θ * I))).mul
      (hf.comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ)).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun θ : ℝ => cexp (-(m * θ * I))).mul
      (hg.comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ)).intervalIntegrable _ _
