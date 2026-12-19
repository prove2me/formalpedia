-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_short_angular_numerator
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:20:44.053599+00:00
-- url     : https://prove2.me/submissions/2e0f1d57-71ed-4df9-b75b-b7124af81e99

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
import Theorems.hex_29.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_rpow_deficit
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both original short-column angular budgets pay the exact signed numerator estimate. -/
theorem _root_.solution (isT : Bool) {s a b m u v V W X Z z h Q k : ℝ}
    (hs : 1 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z)
    (hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h)
    (hangular1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k)
    (hangular2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s) :
    a * Q ^ s ≤ s * (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) := by
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  have hdu := corner_rpow_deficit hs.le hu
  have hdv := corner_rpow_deficit hs.le hv
  have hdV := corner_rpow_deficit hs.le hV
  have hdW := corner_rpow_deficit hs.le hW
  have hweighted := mul_le_mul_of_nonneg_left (add_le_add hdV hdW) hk.1
  have hraw : Q ^ s ≤ s * ((2 - u - v) + k * (2 - V - W)) := by
    nlinarith only [hdu, hdv, hweighted, hangular1, hangular2, hbudget]
  have hfirst : a * (2 - u - v) ≤ m * Z + b * z - (1 - a) := by
    nlinarith only [hpair1]
  have hsecond : 2 - V - W ≤ 1 - a + b * X + (if isT then -1 else 1) * m * h := by
    linarith only [hpair2]
  have hak0 : 0 ≤ a * k := mul_nonneg ha.1 hk.1
  have hak1 : a * k ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right ha.2 hk.1
    nlinarith only [he, hk.2]
  have hweightedSecond := mul_le_mul_of_nonneg_left hsecond hak0
  have hdrop := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hak1) (sub_nonneg.mpr ha.2)
  have hnumerator : a * ((2 - u - v) + k * (2 - V - W)) ≤
      m * Z + b * z + (a * k) * (b * X + (if isT then -1 else 1) * m * h) := by
    nlinarith only [hfirst, hweightedSecond, hdrop]
  have hB : a * ((2 - u - v) + k * (2 - V - W)) ≤
      (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) := by
    cases isT
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hnumerator ⊢
      have hlinear := mul_le_mul_of_nonneg_right hak1
        (add_nonneg (mul_nonneg hb hX) (mul_nonneg hm hh))
      nlinarith only [hnumerator, hlinear]
    · simp only [↓reduceIte, neg_one_mul] at hnumerator ⊢
      have hlinear := mul_le_mul_of_nonneg_right hak1 (mul_nonneg hb hX)
      have hnegative := mul_nonneg hak0 (mul_nonneg hm hh)
      nlinarith only [hnumerator, hlinear, hnegative]
  calc
    a * Q ^ s ≤ a * (s * ((2 - u - v) + k * (2 - V - W))) :=
      mul_le_mul_of_nonneg_left hraw ha.1
    _ = s * (a * ((2 - u - v) + k * (2 - V - W))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hs0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
