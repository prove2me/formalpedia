-- Prove2me | solution 1 for angCoeff_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:16.049555+00:00
-- url     : https://prove2.me/submissions/b7d0b9ea-d849-4e75-9691-7e7a4c4e7f4f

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
theorem _root_.solution {R : ℝ} (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ℂ → ℂ)
    (hf : ∀ n ∈ s, ContinuousOn (f n) (ball 0 R)) (m : ℤ) {ρ : ℝ} (hρ : |ρ| < R) :
    angCoeff (fun z => ∑ n ∈ s, c n * f n z) m ρ = ∑ n ∈ s, c n * angCoeff (f n) m ρ := by
  unfold angCoeff
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have : ∫ θ in (0 : ℝ)..2 * π, cexp (-(m * θ * I)) * (c n * f n (ρ * cexp (θ * I))) =
        c n * ∫ θ in (0 : ℝ)..2 * π, cexp (-(m * θ * I)) * f n (ρ * cexp (θ * I)) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
    rw [this]; ring
  · intro n hn
    refine Continuous.intervalIntegrable ?_ _ _
    exact (by fun_prop : Continuous fun θ : ℝ => cexp (-(m * θ * I))).mul
      (continuous_const.mul ((hf n hn).comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ))
