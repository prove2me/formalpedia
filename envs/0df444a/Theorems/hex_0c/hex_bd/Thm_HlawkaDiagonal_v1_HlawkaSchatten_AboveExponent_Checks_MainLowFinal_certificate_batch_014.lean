-- Prove2me | Theorems.hex_0c.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_014
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:45:40.452237+00:00
-- url     : https://prove2.me/theorems/0cbda465-4cf6-5dbd-903f-84ef37623bd1
-- title:
--   certificate_batch_014
-- statement:
--   The conjunction of the exact original finite certificate statements.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowFinal/Cell015.lean; Git blob 416caca1980039514c94e7699394b16fc8deb4f9; source SHA-256 07745f11297fa08d84c99fea3f899bb07a88d03be6885f58dd31b10d5410d7a3; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_17.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch006
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_67.hex_de.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell015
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014 :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.row = true) := by sorry
