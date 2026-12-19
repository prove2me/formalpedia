-- Prove2me | Theorems.hex_38.hex_29.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_curveTrialTable_checks
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.curveTrialTable_checks
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:48.731967+00:00
-- url     : https://prove2.me/theorems/3829e171-eae7-5cbd-b39d-e5de4008b168
-- title:
--   curveTrialTable_checks
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.curveTrialTable_checks.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/TrialCurveAll.lean; Git blob 2301251748b2e52e6076403014c5872562f56109; source SHA-256 e19a6223deaaf60f4c74c0178a066b3abcf36e42017fd5b84cbe4da8c1f34fbd; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_e1.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveData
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
import Theorems.hex_82.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow00_certificate_batch_001
import Theorems.hex_75.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow01_certificate_batch_001
import Theorems.hex_9d.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow02_certificate_batch_001
import Theorems.hex_a9.hex_ca.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow03_certificate_batch_001
import Theorems.hex_a1.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow10_certificate_batch_001
import Theorems.hex_9e.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow11_certificate_batch_001
import Theorems.hex_79.hex_35.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow12_certificate_batch_001
import Theorems.hex_6a.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow13_certificate_batch_001
import Theorems.hex_02.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow20_certificate_batch_001
import Theorems.hex_48.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow21_certificate_batch_001
import Theorems.hex_e7.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow22_certificate_batch_001
import Theorems.hex_92.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow23_certificate_batch_001
import Theorems.hex_55.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow30_certificate_batch_001
import Theorems.hex_8a.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow31_certificate_batch_001
import Theorems.hex_73.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow32_certificate_batch_001
import Theorems.hex_e5.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_TrialCurveRow33_certificate_batch_001
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every typed original row is checked, with no finite premise or omitted index. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.curveTrialTable_checks : ∀ j r, curveRowCheck j r (curveTrialTable j r) = true := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
