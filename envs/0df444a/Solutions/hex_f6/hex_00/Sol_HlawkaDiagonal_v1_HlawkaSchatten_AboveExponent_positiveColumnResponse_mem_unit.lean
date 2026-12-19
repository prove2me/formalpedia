-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.positiveColumnResponse_mem_unit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:20:20.327423+00:00
-- url     : https://prove2.me/submissions/819f0b62-09eb-4f2f-8286-75f1f71e5b00

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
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

/-- The genuine scalar response lies in the closed unit interval, including every closed axis. -/
theorem _root_.solution {s x t : ℝ} (hs : 1 < s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse s x t ∈ Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht : 0 ≤ t := hx.1.trans hxt
  let B := 1 + t ^ s - x ^ s
  have hxp : x ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hs0.le
  have hB1 : 1 ≤ B := by
    have hh := Real.rpow_le_rpow hx.1 hxt hs0.le
    dsimp only [B]
    linarith only [hh]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have htB : t ^ s ≤ B := by dsimp only [B]; linarith only [hxp]
  have hd : 0 < B ^ (1 / s) := Real.rpow_pos_of_pos hB _
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ht s) htB (one_div_pos.mpr hs0).le
  rw [← Real.rpow_mul ht, mul_one_div_cancel hs0.ne', Real.rpow_one] at hroot
  exact ⟨div_nonneg ht hd.le, (div_le_one hd).mpr hroot⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
