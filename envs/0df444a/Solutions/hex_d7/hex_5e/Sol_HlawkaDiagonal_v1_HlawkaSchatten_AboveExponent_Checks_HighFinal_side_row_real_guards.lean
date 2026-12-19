-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.side_row_real_guards
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:27:41.947455+00:00
-- url     : https://prove2.me/submissions/a38d3fff-c629-4815-a578-74781cd78333

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_96.hex_27.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherSideData
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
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
import Theorems.hex_8a.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_certificate_batch_001
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
import Theorems.hex_c5.hex_18.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rootFence_nonnegative_rat_sound
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalPower
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem all_side_row_guards : (List.finRange 6).all sideRowCheck = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.certificate_batch_001).right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
/-- The original N bounds and clipping guards hold on every actual row, with their exact real exponent. -/
theorem _root_.solution (row : Fin 6) :
    let P := parameterAt row
    let N := sideNAt row
    0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5) ∧
      (N : ℝ) ≤ 2 * (P.h : ℝ) / (3 : ℝ) ^ ((P.U : ℝ) - 1) := by
  let P := parameterAt row
  let N := sideNAt row
  let q := P.U - 1
  have hr := (List.all_eq_true.mp all_side_row_guards) row (by simp)
  have hraw : (decide (0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5)) &&
      rootFence (RatBounds.point 3) q.num.natAbs q.den 0 (2 * P.h / N)) = true := by
    simpa only [sideRowCheck, P, N, q] using hr
  rcases Bool.and_eq_true_iff.mp hraw with ⟨hd, hf⟩
  have hdata : 0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5) := of_decide_eq_true hd
  refine ⟨hdata.1, hdata.2.1, hdata.2.2, ?_⟩
  have hP := support_parameter_domain row
  have hq : 0 ≤ q := by dsimp only [q]; linarith only [hP.1]
  have hbound := (rootFence_nonnegative_rat_sound hq hf
    (show Contains (RatBounds.point 3) (3 : ℝ) from ⟨by norm_num [RatBounds.point], by norm_num [RatBounds.point]⟩)).2
  have hqcast : (q : ℝ) = (P.U : ℝ) - 1 := by dsimp only [q]; push_cast; rfl
  rw [hqcast] at hbound
  push_cast at hbound
  have hN : (0 : ℝ) < N := by exact_mod_cast hdata.1
  have hp : 0 < (3 : ℝ) ^ ((P.U : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
  apply (le_div_iff₀ hp).mpr
  have hh := (le_div_iff₀ hN).mp hbound
  nlinarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
