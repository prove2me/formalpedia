-- Prove2me | Theorems.hex_1b.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_unit_row_deficit
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_unit_row_deficit
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:52:43.947776+00:00
-- url     : https://prove2.me/theorems/1b7369fd-31ad-597e-80d2-5e0bd9473805
-- title:
--   mixed_corner_unit_row_deficit
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.mixed_corner_unit_row_deficit.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/MixedCornerRows.lean; Git blob 98103fc0e4342b9535f6bdbe7e230ebd57070432; source SHA-256 d787f782b003f2b2134de3198af185c69d93b82efa9828b8e139e694782548a0; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

/-- The two original unit rows and their common T-head factor pay the mixed remainder E/(1-E). -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_unit_row_deficit {Y L X Z z h d1 d2 d3 E : ℝ}
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hhz : h ≤ z)
    (hd3 : d3 ∈ Set.Icc (0 : ℝ) 1)
    (hE : h ≤ E) (hE1 : E < 1)
    (hd1 : d1 ≤ 1 - h * d3) (hd2 : d2 ≤ 1 - h * d3)
    (hrow1 : Y * d1 + X * d2 + z * d3 = 1)
    (hrow2 : L * d1 + Z * d2 + h * d3 = 1)
    (hbudget : X + Z + z - h ≤ E) :
    2 - Y - L ≤ E / (1 - E) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
