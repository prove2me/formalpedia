-- Prove2me | solution 1 for l1_peeling_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:06.255026+00:00
-- url     : https://prove2.me/submissions/70a2ac63-a3f7-4844-8261-8fb3a219f3d3

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_b3.hex_39.Thm_l1norm_eq_sum_large_add_small
import Theorems.hex_c1.hex_3f.Thm_sum_small_coords_le
import Theorems.hex_4f.hex_98.Thm_sum_large_coords_le_sqrt_card_mul_norm
import Theorems.hex_77.hex_2f.Thm_sqrt_largeCoords_card_le

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) (τ R : ℝ)
    (hτ : 0 < τ) (hθ : l1norm θ ≤ 2 * R) :
    l1norm θ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ + 2 * R := by
  rw [l1norm_eq_sum_large_add_small θ τ]
  have h1 : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ := by
    calc ∑ j ∈ largeCoords θ τ, ‖θ j‖
        ≤ Real.sqrt (largeCoords θ τ).card * ‖θ‖ := sum_large_coords_le_sqrt_card_mul_norm θ τ
      _ ≤ Real.sqrt (2 * R / τ + 1) * ‖θ‖ := by
          apply mul_le_mul_of_nonneg_right
          · exact sqrt_largeCoords_card_le θ τ R hτ hθ
          · exact norm_nonneg θ
  have h2 : ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ ≤ 2 * R := sum_small_coords_le θ τ R hθ
  linarith
