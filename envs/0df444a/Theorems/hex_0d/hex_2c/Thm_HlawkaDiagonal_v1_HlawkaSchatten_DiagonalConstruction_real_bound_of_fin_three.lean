-- Prove2me | Theorems.hex_0d.hex_2c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_real_bound_of_fin_three
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.real_bound_of_fin_three
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:50.733727+00:00
-- url     : https://prove2.me/theorems/0d2cb002-9901-51a8-83fe-40cb990f7a24
-- title:
--   real_bound_of_fin_three
-- statement:
--   The unchanged original support theorem HlawkaSchatten.DiagonalConstruction.real_bound_of_fin_three.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/DiagonalConstruction/DimensionReduction.lean; Git blob dc64ef051c371cb7d096701b996996fa617fadac; source SHA-256 45318e050e78ddab7ae7b2fd6b9cf5bef56c3cdb3420910ae698a55c9e91ad2e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_3b.hex_07.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_Sparsification
import Definitions.hex_8b.hex_a1.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_WeightedCoordinates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_51.hex_3e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_concaveOn_weightedNorm
import Theorems.hex_fe.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_continuous_weightedNorm
import Theorems.hex_1b.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_exists_sparse_concave_minimizer
import Theorems.hex_b4.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasHlawkaConstant_of_card_le_three
import Theorems.hex_bb.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_reweight
import Theorems.hex_38.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_subtype
import Theorems.hex_81.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_reweight_add
import Theorems.hex_4f.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_weightedNorm_one
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- A real coordinate inequality in dimension three implies the same bound
in every finite coordinate dimension, for constants at least one half. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.real_bound_of_fin_three {p K : ℝ} (hp : 1 < p) (hK : 1 / 2 ≤ K)
    (h3 : _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin 3 → ℝ) → ℝ) K) :
    _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (ι → ℝ) → ℝ) K := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
