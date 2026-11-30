-- Prove2me | solution 1 for l1pmf_mean_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:01:23.92174+00:00
-- url     : https://prove2.me/submissions/a552d507-0ca1-4841-8791-f01690b2bb43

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
import Theorems.hex_06.hex_6b.Thm_abs_mul_sgn

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hθ : l1norm θ ≤ R) (j : Fin d) :
    ∫ o, (vecθ θ R o) j ∂(l1pmf θ R hθ).toMeasure = θ j := by
  classical
  -- integral as finite sum using PMF.integral_eq_sum
  rw [PMF.integral_eq_sum]
  -- Split sum over Option using Fintype.sum_option
  rw [Fintype.sum_option]
  -- The none term contributes 0
  simp only [vecθ, WithLp.ofLp_zero, Pi.zero_apply, smul_zero, zero_add]
  -- For EuclideanSpace, use single_apply and collapse the sum
  simp only [PiLp.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq Finset.univ j (fun x => _ • (R * sgn (θ x)))]
  simp only [Finset.mem_univ, ite_true]
  -- Now simplify the PMF value and sign
  simp only [l1pmf, PMF.ofFintype_apply]
  have hnorm_nonneg : 0 ≤ ‖θ j‖ := norm_nonneg _
  have hpos : 0 ≤ ‖θ j‖ / R := div_nonneg hnorm_nonneg (le_of_lt hR)
  rw [ENNReal.toReal_ofReal hpos]
  -- Use sgn and norm relationship: |θ j| / R * (R * sgn(θ j)) = |θ j| * sgn(θ j) = θ j
  rw [Real.norm_eq_abs, smul_eq_mul]
  have hRne : R ≠ 0 := ne_of_gt hR
  field_simp
  rw [abs_mul_sgn]
