-- Prove2me | Theorems.hex_41.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_head_mass_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.ddd_head_mass_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:35:20.759618+00:00
-- url     : https://prove2.me/theorems/41e708b9-0a19-595c-aad2-33b789fb5353
-- title:
--   ddd_head_mass_lower
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.ddd_head_mass_lower.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/DDDAngularAlgebra.lean; Git blob c734eb3f433102f40f4c7bb0b36722b8c4538176; source SHA-256 a21155fe9f036dda2baa39cb7625cee88322e4ecf126cf5a7a56f5ba61bb7cab; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_6c.hex_b2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_DDDAngularAlgebra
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
open Set
open scoped BigOperators
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.ddd_head_mass_lower {ell q : ℝ} (hl0 : 0 ≤ ell) (hl1 : ell ≤ 1)
    (hq : 1 ≤ q) (z : Fin 3 → ℝ) (y : Fin 4 → Fin 3 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ h i, 0 ≤ y h i)
    (hcap : ∀ h i, dddCharges ell h * y h i ≤ 1)
    (hbudget : ∀ i, ∑ h : Fin 4, dddCharges ell h * y h i = 2)
    (hmass : ∀ h, ∑ i : Fin 3, z i * y h i ^ q = 1) :
    3-ell ≤ ∑ i : Fin 3, z i := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
