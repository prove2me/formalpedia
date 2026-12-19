-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.original_capped_power_exponent_convex
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:03:44.517173+00:00
-- url     : https://prove2.me/submissions/0ba5e3d1-7719-46c2-86de-db3965a1390a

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
import Theorems.hex_ac.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_power_exponent_convex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem positive_mix {a b x y tau : ℝ} (htau : 0 < tau)
    (hx : tau ≤ x) (hy : tau ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have he : a * tau + b * tau = tau := by rw [← add_mul, hab, one_mul]
  linarith only [h1, h2, he, htau]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original capped bonus is convex; ratios above one give an actual constant, not a power. -/
theorem _root_.solution {Y tau : ℝ} (hY : 0 ≤ Y) (htau : 0 < tau) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => min 1 (Y ^ (1 + t))) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := htau.trans_le hx
  have hy0 : 0 < y := htau.trans_le hy
  have hm0 := positive_mix htau hx hy ha hb hab
  have hx1 : 0 ≤ 1 + x := by linarith only [hx0]
  have hy1 : 0 ≤ 1 + y := by linarith only [hy0]
  have hm1 : 0 ≤ 1 + (a * x + b * y) := by linarith only [hm0]
  simp only [smul_eq_mul]
  by_cases hY1 : Y ≤ 1
  · rw [min_eq_right (Real.rpow_le_one hY hY1 hm1),
      min_eq_right (Real.rpow_le_one hY hY1 hx1),
      min_eq_right (Real.rpow_le_one hY hY1 hy1)]
    have hmix := (original_power_exponent_convex hY
      (by linarith only [htau] : 0 < 1 + tau)).2
      (show (1 + x : ℝ) ∈ Set.Ici (1 + tau) by change 1 + tau ≤ 1 + x; exact add_le_add le_rfl hx)
      (show (1 + y : ℝ) ∈ Set.Ici (1 + tau) by change 1 + tau ≤ 1 + y; exact add_le_add le_rfl hy) ha hb hab
    simp only [smul_eq_mul] at hmix
    have he : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
      linarith only [hab]
    rwa [he] at hmix
  · have hYge : 1 ≤ Y := (lt_of_not_ge hY1).le
    rw [min_eq_left (Real.one_le_rpow hYge hm1),
      min_eq_left (Real.one_le_rpow hYge hx1),
      min_eq_left (Real.one_le_rpow hYge hy1)]
    linarith only [hab]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
