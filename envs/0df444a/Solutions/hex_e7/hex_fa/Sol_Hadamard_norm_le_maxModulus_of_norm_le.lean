-- Prove2me | solution 1 for Hadamard.norm_le_maxModulus_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:59.858046+00:00
-- url     : https://prove2.me/submissions/6a707d73-29fb-43a8-ba56-910b8f7a7f6b

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_11.hex_8d.Thm_Hadamard_norm_le_maxModulus_on_circle

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (hf : Differentiable ℂ f) {R : ℝ} (_hR : 0 < R)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ‖f w‖ ≤ maxModulus f R := by
  have hcont : Continuous f := hf.continuous
  by_cases hw_strict : ‖w‖ < R
  · -- Interior point: apply the maximum modulus principle on the ball.
    set U := Metric.ball (0 : ℂ) R with hU_def
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
    have hf_diffcont : DiffContOnCl ℂ f U := by
      constructor
      · intro z hz
        have : DifferentiableAt ℂ f z := hf.differentiableAt
        exact this.differentiableWithinAt
      · intro z hz
        have : DifferentiableAt ℂ f z := hf.differentiableAt
        exact this.continuousAt.continuousWithinAt
    have hw_closure : w ∈ closure U := by
      apply subset_closure
      simpa [U, Metric.mem_ball] using hw_strict
    apply Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hf_diffcont _ hw_closure
    intro z hz
    have hz_sphere : ‖z‖ = R := by
      have hz_le : ‖z‖ ≤ R := by
        have := frontier_subset_closure hz
        have := Metric.closure_ball_subset_closedBall this
        simpa [Metric.mem_closedBall] using this
      have hz_ge : R ≤ ‖z‖ := by
        by_contra h
        push Not at h
        have : z ∈ U := by simp [U, Metric.mem_ball, h]
        have hz_interior : z ∈ interior U := by
          rw [Metric.isOpen_ball.interior_eq]
          exact this
        have h_disj : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
        have : z ∉ frontier U := Set.disjoint_left.mp h_disj hz_interior
        exact this hz
      exact le_antisymm hz_le hz_ge
    exact norm_le_maxModulus_on_circle f hcont hz_sphere
  · -- Boundary point: `‖w‖ = R`.
    have hw_eq : ‖w‖ = R := le_antisymm hw (le_of_not_gt hw_strict)
    exact norm_le_maxModulus_on_circle f hcont hw_eq
end Hadamard
