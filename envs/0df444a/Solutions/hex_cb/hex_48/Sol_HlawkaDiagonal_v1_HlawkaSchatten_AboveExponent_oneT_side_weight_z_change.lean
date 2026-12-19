-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_weight_z_change
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:41.310592+00:00
-- url     : https://prove2.me/submissions/c54c22c0-e893-410e-a812-4f7cd1cb665f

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

/-- The original z-to-d change is valid at both closed endpoints, without a1-z denominator. -/
theorem _root_.solution {N z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let d := (1 - z) / (1 + z)
    d ∈ Set.Icc (0 : ℝ) 1 ∧
      (N / 2) / (1 + 2 * z ^ 2 / 3) =
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) := by
  let d := (1 - z) / (1 + z)
  have hden : 0 < 1 + z := by linarith only [hz.1]
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hz.2) hden.le
  have hd1 : d ≤ 1 := (div_le_one hden).mpr (by linarith only [hz.1])
  have hD : 0 < 5 + 2 * d + 5 * d ^ 2 := by nlinarith only [hd0, sq_nonneg d]
  have hZ : 0 < 1 + 2 * z ^ 2 / 3 := by positivity
  refine ⟨⟨hd0, hd1⟩, ?_⟩
  apply (div_eq_div_iff hZ.ne' hD.ne').mpr
  change (N / 2) * (5 + 2 * d + 5 * d ^ 2) =
    (3 * N / 2) * (1 + d) ^ 2 * (1 + 2 * z ^ 2 / 3)
  simp only [d]
  field_simp [hden.ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
