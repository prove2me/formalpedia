-- Prove2me | Theorems.hex_42.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_cost_contradiction
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_angular_cost_contradiction
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:20:16.272182+00:00
-- url     : https://prove2.me/theorems/42a16f08-1564-5bf1-8492-662ce3b4b1ec
-- title:
--   oneT_angular_cost_contradiction
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_angular_cost_contradiction.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/OneTAngularCost.lean; Git blob 74a0c63f49982c4ab8ed69f8ece648682cbe5cf3; source SHA-256 070698e3ff11b02e9260177078c8cf73bc0497d9ef172a4a9b867fe6a3326dab; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_a1.hex_10.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original angular power identity, two-deficit weight and strict side comparison contradict the cost upper. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_angular_cost_contradiction {s x g z L k i j w D : ℝ} (hs : 2 ≤ s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g)
    (hangular : x ^ s + g ^ s = 1 + z ^ s)
    (hkL : k ≤ L) (hw : 0 ≤ w) (hwk : w < k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hsum : 2 * w ≤ i + j) (hD : 0 < D)
    (hupper : (x - z) * (L - (k - i) * (1 - x)) +
      (g - z) * (L - (k - j) * (1 - g)) ≤ L * (1 - z) - D)
    (hside : ((k - w) * (1 + z) - L + w * |x - g|) *
      ((1 - z) ^ 2 - |x - g| ^ 2) < 2 * (1 + z) * D) : False := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
