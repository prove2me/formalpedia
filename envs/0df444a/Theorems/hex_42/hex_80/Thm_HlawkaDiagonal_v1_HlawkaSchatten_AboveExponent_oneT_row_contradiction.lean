-- Prove2me | Theorems.hex_42.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_row_contradiction
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_row_contradiction
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:39:06.956639+00:00
-- url     : https://prove2.me/theorems/4280083e-58ab-5620-bccc-d8eaf8aac99e
-- title:
--   oneT_row_contradiction
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_row_contradiction.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/OneTRowContradiction.lean; Git blob e9695871937ea1a10f9f7aa14eab1f8ecef96884; source SHA-256 fbf700f511df3f6c712a29cccbac1eff20059b4f054e36259e8acc5eb9f13481; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_96.hex_27.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherSideData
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
import Theorems.hex_0e.hex_14.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_oneT_side_row_angular
import Theorems.hex_4e.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_side_family_domain
import Theorems.hex_d7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_side_row_real_guards
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
import Theorems.hex_42.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_cost_contradiction
import Theorems.hex_a1.hex_10.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_geometry
import Theorems.hex_1e.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_clipped_joint_weights
import Theorems.hex_f6.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_normalized_cost_upper
import Theorems.hex_8c.hex_30.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_pair_cost_rescale
import Theorems.hex_45.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_row_capped_pair_transfer
import Theorems.hex_f6.hex_00.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveColumnResponse_mem_unit
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Checks.HighFinal
/-- Original same-norm column equations and the actual cost identity contradict every checked high row. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_row_contradiction (row : Fin 6) {s x g z t t' a b m d d' J J' L Delta : ℝ}
    (hs : 2 ≤ s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g) (ht : x ≤ t) (ht' : g ≤ t')
    (hangular : x ^ s + g ^ s = 1 + z ^ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hJ : 0 ≤ J) (hJ' : 0 ≤ J')
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hgeom' : m * (g - z) = a * (t' - g) + d' * g)
    (hdef : min b m * J / s ≤ d) (hdef' : min a m * J' / s ≤ d')
    (hjoint : 2 / ((3 : ℝ) ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤ J + J')
    (hL : 0 < L) (hLL : L ≤ ((parameterAt row).L : ℝ))
    (hDelta : ((parameterAt row).D : ℝ) ≤ Delta)
    (hcost : m * (L * (1 - z) - Delta) =
      b * (L * (t - positiveColumnResponse s x t) +
        (1 - L) * (1 - positiveColumnResponse s x t) + Delta) + d +
      a * (L * (t' - positiveColumnResponse s g t') +
        (1 - L) * (1 - positiveColumnResponse s g t') + Delta) + d') : False := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
