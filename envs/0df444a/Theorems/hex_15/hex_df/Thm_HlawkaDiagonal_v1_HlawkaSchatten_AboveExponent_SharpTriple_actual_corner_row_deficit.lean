-- Prove2me | Theorems.hex_15.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_corner_row_deficit
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_corner_row_deficit
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T03:05:42.509867+00:00
-- url     : https://prove2.me/theorems/15df7650-f9b0-5e8e-847f-b615ae59018a
-- title:
--   actual_corner_row_deficit
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.actual_corner_row_deficit.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/ActualCornerRowDeficit.lean; Git blob 4eecb20024fc022fd7c56d2478ae4770515fe8e2; source SHA-256 4847eaf27098981a6f9f1778c24f12109f46af4ddbc55347dce06b2361627492; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_55.hex_13.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualShortCorner
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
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
import Theorems.hex_31.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_bootstrap
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
import Theorems.hex_51.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_head_power_domains
import Theorems.hex_af.hex_9a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_row_at_heads
import Theorems.hex_4d.hex_09.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_one_add_input_lt_complementary_pairs
import Theorems.hex_9c.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_other_head_power
import Theorems.hex_96.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_other_diagonal
import Theorems.hex_86.hex_bc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_power_domains
import Theorems.hex_7c.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_joint_power
import Theorems.hex_1b.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_unit_row_deficit
import Theorems.hex_d9.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_negative_corner_unit_row_deficit
import Theorems.hex_ed.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rpow_overlap_le
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
/-- Both actual short unit rows retain the original signed error and common head factor. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_corner_row_deficit {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isLongT isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hkind0 : if isLongT then Y.IsTColumn 0 0 else Y.IsDColumn 0 0)
    (hhead0 : isLongT = true → stationarityTotal Y.inputs 0 < Y.pairUnit 0 0)
    (hD : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let E := Y.shortCornerSize isT ^ p
    2 - Y.columnAbsRatio 0 0 1 ^ p - Y.columnAbsRatio 0 0 2 ^ p ≤ E / (1 - E) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
