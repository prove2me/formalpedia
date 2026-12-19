-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.norm_square_line_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:55:45.25732+00:00
-- url     : https://prove2.me/submissions/f33c798e-d791-4d59-b313-1f4da5ea9eac

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_27.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_norm_square_line
import Theorems.hex_63.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_norm_square_slope_line
import Theorems.hex_db.hex_66.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_norm_square_curvature_le
import Theorems.hex_01.hex_8a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_quadratic_upper_of_slope_bound
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The original finite-dimensional smoothness inequality along an actually nonzero line. -/
theorem _root_.solution {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hpath : ∀ t : ℝ, v + t • h ≠ 0) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + y • h) ^ 2 ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ 2 +
      (2 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h) * y + (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 * y ^ 2 := by
  let f := fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h) ^ 2
  let g := fun t : ℝ => 2 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h) * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (v + t • h) h
  let h2 := fun t : ℝ => 2 * (_root_.HlawkaSchatten.DiagonalConstruction.normSlope p (v + t • h) h ^ 2 +
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h) * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h)
  let K := 2 * (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2
  have hf (t : ℝ) : HasDerivAt f (g t) t := hasDerivAt_norm_square_line hp v h t (hpath t)
  have hg (t : ℝ) : HasDerivAt g (h2 t) t := hasDerivAt_norm_square_slope_line hp v h t (hpath t)
  have hbound (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) y) : h2 t ≤ K := by
    have hh := mul_le_mul_of_nonneg_left (norm_square_curvature_le hp (v + t • h) h (hpath t))
      (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [h2, K]
    nlinarith only [hh]
  have hh := quadratic_upper_of_slope_bound hy hf hg hbound
  have hK : K / 2 = (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p h ^ 2 := by dsimp only [K]; ring
  rw [hK] at hh
  simpa only [f, g, zero_smul, add_zero] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
