-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_row_lower_power
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:56.311383+00:00
-- url     : https://prove2.me/submissions/6bf3fe1c-bc97-4cca-92d1-a1c4506dc036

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
import Theorems.hex_2f.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_lower_power
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual row deficit pays both individual roots and the original joint lower power. -/
theorem _root_.solution {p s Y L W : ℝ} (hp : 0 < p) (hs : 0 < s) (hsp : s ≤ p)
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hdef : 2 - Y ^ p - L ^ p ≤ W) :
    (1 - W) ^ (1 / p) ≤ Y ∧ (1 - W) ^ (1 / p) ≤ L ∧
      1 + (1 - W) ^ (s / p) ≤ Y ^ s + L ^ s := by
  have hYp : Y ^ p ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hY.1 hY.2 hp.le
  have hLp : L ^ p ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hL.1 hL.2 hp.le
  have hYW : 1 - W ≤ Y ^ p := by linarith only [hLp, hdef]
  have hLW : 1 - W ≤ L ^ p := by linarith only [hYp, hdef]
  have hroot (x : ℝ) (hx : 0 ≤ x) (hbound : 1 - W ≤ x ^ p) : (1 - W) ^ (1 / p) ≤ x := by
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr hW.2) hbound (one_div_pos.mpr hp).le
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one] at hh
    exact hh
  refine ⟨hroot Y hY.1 hYW, hroot L hL.1 hLW, ?_⟩
  let B := Y ^ p + L ^ p - 1
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hdef, hW.2]
  let z := B ^ (1 / p)
  have hz : 0 ≤ z := Real.rpow_nonneg hB _
  have hzp : z ^ p = B := by
    dsimp only [z]
    rw [← Real.rpow_mul hB, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hangular : Y ^ p + L ^ p = 1 + z ^ p := by rw [hzp]; dsimp only [B]; ring
  have hsum := oneT_angular_lower_power hp hs.le hsp hY hL hz hangular
  have hbase : 1 - W ≤ B := by dsimp only [B]; linarith only [hdef]
  have hchange := Real.rpow_le_rpow (sub_nonneg.mpr hW.2) hbase (div_nonneg hs.le hp.le)
  have he : (1 / p) * s = s / p := by ring
  have hzs : z ^ s = B ^ (s / p) := by dsimp only [z]; rw [← Real.rpow_mul hB, he]
  rw [hzs] at hsum
  linarith only [hsum, hchange]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
