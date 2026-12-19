-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tEndpointPower_primed_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:12:45.241707+00:00
-- url     : https://prove2.me/submissions/aacf58e2-5acd-49c2-a44f-ffed66624dbe

import Definitions.hex_c0.hex_2f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpointBudgets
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
import Theorems.hex_37.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_angular_parameter_excess_nonpos
import Theorems.hex_d4.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tEndpointPower_mem
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original projected endpoint has its exact unprimed angular budget. -/
private theorem tEndpointPower_budget {ell G0 G1 G2 r : ℝ}
    (hbudget : ell * G0 + (2 - ell) * (G1 + G2) = 2) :
    ell * tEndpointPower r G0 +
      (2 - ell) * (tEndpointPower r G1 + tEndpointPower r G2) = 2 + (2 - ell) * r := by
  unfold tEndpointPower
  linear_combination (1 - r) * hbudget
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original T endpoint has nonpositive primed excess for every nonnegative multiplier. -/
theorem _root_.solution {ell ell' G0 G1 G2 r D : ℝ}
    (hell : ell < 2) (hprime : ell ≤ ell') (hD : 0 ≤ D)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hG0 : G0 ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : ell * G0 + (2 - ell) * (G1 + G2) = 2) :
    D * (ell' * tEndpointPower r G0 +
      (2 - ell') * (tEndpointPower r G1 + tEndpointPower r G2) -
        (2 + (2 - ell') * r)) ≤ 0 :=
  angular_parameter_excess_nonpos hell hprime (tEndpointPower_mem hr hG0).2 hD
    (tEndpointPower_budget hbudget)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
