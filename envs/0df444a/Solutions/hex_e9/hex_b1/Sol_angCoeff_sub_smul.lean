-- Prove2me | solution 1 for angCoeff_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:40.565132+00:00
-- url     : https://prove2.me/submissions/4e0bdff6-9c34-4d6a-be57-492094fcfbc1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f g : ℂ → ℂ} {ρ : ℝ} (hf : Continuous fun θ : ℝ => f (ρ * cexp (θ * I)))
    (hg : Continuous fun θ : ℝ => g (ρ * cexp (θ * I))) (c : ℂ) (n : ℤ) :
    angCoeff (fun z => f z - c * g z) n ρ = angCoeff f n ρ - c * angCoeff g n ρ := by
  unfold angCoeff
  have he : Continuous fun θ : ℝ => cexp (-(n * θ * I)) := by fun_prop
  have h1 : Continuous fun θ : ℝ => cexp (-(n * θ * I)) * f (ρ * cexp (θ * I)) := he.mul hf
  have h2 : Continuous fun θ : ℝ => cexp (-(n * θ * I)) * (c * g (ρ * cexp (θ * I))) :=
    he.mul (continuous_const.mul hg)
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _)]
  · simp_rw [mul_left_comm (cexp _) c]
    rw [intervalIntegral.integral_const_mul]
    ring
  · exact h2.intervalIntegrable _ _
