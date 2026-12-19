-- Prove2me | Theorems.hex_34.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_not_low_cell_payload
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.not_low_cell_payload
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T03:27:15.539836+00:00
-- url     : https://prove2.me/theorems/34d77197-3278-5532-8eea-d7cd84b43baf
-- title:
--   not_low_cell_payload
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.not_low_cell_payload.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/MainLowPayloadExclusion.lean; Git blob 622bbab28f5fb16e72a9e0146882c9a9321820be; source SHA-256 5339834af0c0f4568ac320cb477963ca8180ad257d66757ac30a14f255ef6c38; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_8d.hex_f7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_f3.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualFeatures
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
import Definitions.hex_73.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowVertexPrimal
import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
import Definitions.hex_78.hex_e3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportCoefficients
import Definitions.hex_29.hex_aa.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportLower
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
import Theorems.hex_f8.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_bonus_real_nonneg
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_ac.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_coefficient_cast
import Theorems.hex_de.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_vertex_primal_strict
import Theorems.hex_75.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_actual_vertex_identity
import Theorems.hex_c3.hex_cf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_t_support_ge_actual_target
import Theorems.hex_ba.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_original_vertex_size_identity
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_44.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_vertex_target_mix
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- A complete original payload excludes the actual D/D/T triple on its exact guarded vertex hull. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.not_low_cell_payload {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (cell : LowCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hwsum : (∑ v, w v) = 1)
    (hn : ∀ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) = ∑ v, w v * ((cell.parameters v).point j : ℝ))
    (htag : ∀ v, (cell.parameters v).ProjectionContains
      (Y.columnAbsRatio 2 2 2 ^ (p - 1))) : False := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
