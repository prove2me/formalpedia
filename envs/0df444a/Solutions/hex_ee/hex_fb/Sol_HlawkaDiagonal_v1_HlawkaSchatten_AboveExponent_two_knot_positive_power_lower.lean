-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_positive_power_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:32:16.283917+00:00
-- url     : https://prove2.me/submissions/112f1eec-e4f1-448c-af67-9246a7ee5bc5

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

/-- Weighted AM-GM, including zero angular entries and zero mixing weights. -/
theorem _root_.solution {a b g0 g1 Y t0 t1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hY : 0 ≤ Y)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (g0^a*g1^b)*Y^(a*t0+b*t1) ≤ a*g0*Y^t0+b*g1*Y^t1 := by
  have hmix : 0 < a*t0+b*t1 := by
    have hm : 0 < min t0 t1 := lt_min ht0 ht1
    have h0 := mul_le_mul_of_nonneg_left (min_le_left t0 t1) ha
    have h1 := mul_le_mul_of_nonneg_left (min_le_right t0 t1) hb
    have he : a*min t0 t1+b*min t0 t1=min t0 t1 := by rw [← add_mul,hab,one_mul]
    linarith only [hm,h0,h1,he]
  by_cases hz : Y=0
  · simp only [hz,Real.zero_rpow ht0.ne',Real.zero_rpow ht1.ne',Real.zero_rpow hmix.ne',
      mul_zero,add_zero,le_refl]
  · have hY0 : 0 < Y := lt_of_le_of_ne hY (Ne.symm hz)
    have h := Real.geom_mean_le_arith_mean2_weighted ha hb
      (mul_nonneg hg0.le (Real.rpow_nonneg hY t0))
      (mul_nonneg hg1.le (Real.rpow_nonneg hY t1)) hab
    have he : (g0*Y^t0)^a*(g1*Y^t1)^b = (g0^a*g1^b)*Y^(a*t0+b*t1) := by
      rw [Real.mul_rpow hg0.le (Real.rpow_nonneg hY t0),
        Real.mul_rpow hg1.le (Real.rpow_nonneg hY t1),
        ← Real.rpow_mul hY, ← Real.rpow_mul hY,
        show a*t0+b*t1=t0*a+t1*b by ring,Real.rpow_add hY0]
      ring
    rw [he] at h
    simpa only [mul_assoc] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
