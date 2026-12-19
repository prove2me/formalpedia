-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.symmetric_power_sum_mono_exponent
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:18:24.521487+00:00
-- url     : https://prove2.me/submissions/67e1926f-f547-41d7-9ba4-c9284a2f3f63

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

/-- The original symmetric charge sum increases with its exponent on the whole rangeq>=r>=1. -/
theorem _root_.solution {r q x : ℝ} (hr : 1 ≤ r) (hrq : r ≤ q)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (2 - x) ^ r + x ^ r ≤ (2 - x) ^ q + x ^ q := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 ≤ 2 - x := by linarith only [hx.2]
  let M := ((2 - x) ^ r + x ^ r) / 2
  have hfirst := (convexOn_rpow hr).2 ha hx.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hfirst
  rw [show (1 / 2 : ℝ) * (2 - x) + (1 / 2) * x = 1 by ring, Real.one_rpow] at hfirst
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith only [hfirst]
  have hratio : 1 ≤ q / r := (one_le_div hr0).mpr hrq
  have hsecond := (convexOn_rpow hratio).2 (Real.rpow_nonneg ha r) (Real.rpow_nonneg hx.1 r)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsecond
  rw [show (1 / 2 : ℝ) * (2 - x) ^ r + (1 / 2) * x ^ r = M by dsimp only [M]; ring,
    ← Real.rpow_mul ha, ← Real.rpow_mul hx.1] at hsecond
  have he : r * (q / r) = q := by field_simp [hr0.ne']
  simp only [he] at hsecond
  have hinc := Real.rpow_le_rpow_of_exponent_le hM hratio
  rw [Real.rpow_one] at hinc
  dsimp only [M] at hinc hsecond
  nlinarith only [hinc, hsecond]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
