-- Prove2me | Theorems.hex_10.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_entropy_length_drift
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.entropy_length_drift
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:30:00.271251+00:00
-- url     : https://prove2.me/theorems/10ba33ec-cfd2-52df-921d-5af889c85597
-- title:
--   entropy_length_drift
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.entropy_length_drift.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/EntropyLengthDrift.lean; Git blob c68416b4fe83df9e7ee05f673c5d55452d800a52; source SHA-256 b87e5e48f9145d69b1899963dde7730f819c8645117bd9eb246ec2191bc9fb00; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_6a.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyDriftFoundations
import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_bb.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_classicalPowerDefect_eq
import Theorems.hex_3c.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_matched_defect
import Theorems.hex_08.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_classicalPowerDefect_at_critical
import Theorems.hex_0e.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_classicalPowerDefect_hasDerivAt_exponent
import Theorems.hex_a8.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_criticalExponent_mem_drift_interval
import Theorems.hex_8e.hex_2c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_exp_le_geometric
import Theorems.hex_ff.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_compare_three
import Theorems.hex_f6.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_integratingFactor_quadratic_bound
import Theorems.hex_ae.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_hasDerivAt
import Theorems.hex_f7.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_le_chord
import Theorems.hex_2a.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_mem
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual sharp equality converts the fixed-input estimate to the original length drift. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.entropy_length_drift {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (x : SharpTriple p) (i : Fin 3) :
    (1 - sharpReciprocal p) *
      (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1) ≤
      (1 / criticalExponent - 1 / p) *
        ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x.inputs i) /
        (1 - (11 / 20) * (1 / criticalExponent - 1 / p)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
