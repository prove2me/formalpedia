-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_normalized_cost_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:20:56.371403+00:00
-- url     : https://prove2.me/submissions/2e342436-7187-4832-9eb0-d3ccb003e68c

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

/-- The actual total cost upper bound implies the exact normalized table cost upper bound. -/
theorem _root_.solution {L L0 D Delta m z S : ℝ} (hL : 0 < L) (hL0 : 0 < L0)
    (hLL0 : L ≤ L0) (hD : 0 ≤ D) (hDelta : D ≤ Delta) (hm : 0 < m)
    (hcost : (L / L0) * m * S ≤ m * (L * (1 - z) - Delta)) :
    S ≤ L0 * (1 - z) - D := by
  let rho := L / L0
  have hr : 0 < rho := div_pos hL hL0
  have hr1 : rho ≤ 1 := (div_le_one hL0).mpr hLL0
  have hgap : 0 ≤ Delta - rho * D := by
    have hh := mul_le_mul_of_nonneg_right hr1 hD
    nlinarith only [hh, hDelta]
  have hnonneg := mul_nonneg hm.le hgap
  have hid : (rho * m) * (L0 * (1 - z) - D) - m * (L * (1 - z) - Delta) =
      m * (Delta - rho * D) := by
    dsimp only [rho]
    field_simp [hL0.ne']
    <;> ring
  have hup : m * (L * (1 - z) - Delta) ≤ (rho * m) * (L0 * (1 - z) - D) := by
    nlinarith only [hid, hnonneg]
  have hscaled : (rho * m) * S ≤ (rho * m) * (L0 * (1 - z) - D) := by
    change rho * m * S ≤ _ at hcost
    exact hcost.trans hup
  exact (mul_le_mul_iff_right₀ (mul_pos hr hm)).mp (by convert! hscaled using 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
