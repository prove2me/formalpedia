-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.comparable_angular_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:49.039852+00:00
-- url     : https://prove2.me/submissions/6ed37b62-7ec5-4ae7-8ae5-1482e4e01e43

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- The original comparable-weight argument keeps the entire positive-excess charge. -/
private theorem comparable_angular_lower (y u : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu0 : ∀ i, r ≤ u i) (hu1 : ∀ i, u i ≤ (3/2)*r) :
    r*(3-(∑ i, y i))-(r/2)*(∑ i, max (y i-1) 0) ≤ ∑ i, u i*(1-y i) := by
  have hpoint (i : Fin 3) : r*(1-y i)-(r/2)*max (y i-1) 0 ≤ u i*(1-y i) := by
    by_cases hy : y i ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr hy)]
      have hh := mul_le_mul_of_nonneg_right (hu0 i) (sub_nonneg.mpr hy)
      simpa only [mul_zero,sub_zero] using hh
    · rw [max_eq_left (by linarith only [hy] : 0 ≤ y i-1)]
      have hh := mul_le_mul_of_nonpos_right (hu1 i) (by linarith only [hy] : 1-y i ≤ 0)
      nlinarith only [hh]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  simpa using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- Original peak inequality (P) includes zero minimum and all boundary entries. -/
theorem _root_.solution (y u : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu0 : ∀ i, r ≤ u i) (hu1 : ∀ i, u i ≤ (3/2)*r)
    (hexcess : (∑ i,max (y i-1) 0) ≤ 1) (hsum : (∑ i,y i) ≤ 5/2) :
    0 ≤ ∑ i,u i*(1-y i) := by
  have h := comparable_angular_lower y u hr hu0 hu1
  have hp := mul_le_mul_of_nonneg_left hexcess (by positivity : 0 ≤ r/2)
  have hs := mul_le_mul_of_nonneg_left hsum hr
  nlinarith only [h,hp,hs]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
