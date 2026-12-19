-- Prove2me | Theorems.hex_14.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_column_fee_payment
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_column_fee_payment
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:40:44.438176+00:00
-- url     : https://prove2.me/theorems/149359ff-110f-536e-b250-ef2390664f41
-- title:
--   two_knot_column_fee_payment
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.two_knot_column_fee_payment.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TwoKnotColumnPayment.lean; Git blob c5996e5b348a9297f07e0798622e747ac4cadb56; source SHA-256 a2d47095ab6c52ff28d5badcb3aaeacc637e55649757b8f1d97057f3e410069a; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_32.hex_25.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TwoKnotColumnPayment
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
import Theorems.hex_07.hex_71.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_complement_power_lower
import Theorems.hex_66.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_positive_power_with_fee
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original triangle bound pays exactly the same fee, with no replacement norm. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_column_fee_payment {a b g0 g1 x n0 n1 n2 t0 t1 P N : ℝ}
    (Y : Fin 4 → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg : g0 ≤ g1)
    (hx : 0 ≤ x) (hcap0 : g0*x ≤ 1) (hcap1 : g1*x ≤ 1)
    (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hY : ∀ j,0 ≤ Y j) (hY2 : Y 2 ≤ 1) (hY3 : Y 3 ≤ 1)
    (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hp0 : Y 0^(a*t0+b*t1)+n0*Y 1^(a*t0+b*t1)=P)
    (hp1 : n1*Y 2^(a*t0+b*t1)+n2*Y 3^(a*t0+b*t1)=P) (hPN : P ≤ N) :
    P ≤ a*dddLinearColumn g0 x n0 n1 n2 Y t0+b*dddLinearColumn g1 x n0 n1 n2 Y t1+
      x*((g0-g1)^2/(8*min g0 g1))*N := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
