-- Prove2me | Theorems.hex_45.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_row_capped_pair_transfer
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_row_capped_pair_transfer
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:35:23.841623+00:00
-- url     : https://prove2.me/theorems/451d59c9-8489-5bab-afcc-31d515f00df8
-- title:
--   oneT_row_capped_pair_transfer
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_row_capped_pair_transfer.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/OneTRowTransfer.lean; Git blob b258e8ae0b2c6b1fe73493bd17a0d55eab943ea2; source SHA-256 c1e0eb4a1d244c16d740a884b86488d5d6666e68bce515bf9e3251c5e25e0e41; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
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
import Theorems.hex_ca.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_oneT_uniform_scalar_envelope
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
import Theorems.hex_ac.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_pair_deficit_transfer
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Checks.HighFinal
/-- The original capped pair transfer, with all finite row and scalar-envelope hypotheses discharged. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_row_capped_pair_transfer (row : Fin 6) {s x z t j b m d : ℝ}
    (hs : 1 < s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) x) (hxt : x ≤ t)
    (hj : 0 ≤ j) (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hdef : min b m * j / s ≤ d) :
    let P := parameterAt row
    let i := min (P.v : ℝ) ((P.h : ℝ) * j)
    m * (x - z) * ((P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x)) ≤
      b * ((P.L : ℝ) * (t - positiveColumnResponse s x t) +
        (1 - (P.L : ℝ)) * (1 - positiveColumnResponse s x t) + (P.D : ℝ)) + d := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
