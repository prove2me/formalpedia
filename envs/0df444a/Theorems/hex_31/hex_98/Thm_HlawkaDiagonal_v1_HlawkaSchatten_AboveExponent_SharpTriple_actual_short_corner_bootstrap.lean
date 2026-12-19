-- Prove2me | Theorems.hex_31.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_bootstrap
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_short_corner_bootstrap
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:39:47.346777+00:00
-- url     : https://prove2.me/theorems/3198574e-3a93-5cec-a9e6-038fdee174c7
-- title:
--   actual_short_corner_bootstrap
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.actual_short_corner_bootstrap.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/ActualShortCorner.lean; Git blob afb7eda8f9000f458bd28400a29163b61548f6f0; source SHA-256 59c74c27d855c6139a49512a4f358bba36d6eff2299f82ec7867098ccb746175; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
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
import Theorems.hex_34.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_angular
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
import Theorems.hex_4d.hex_09.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_one_add_input_lt_complementary_pairs
import Theorems.hex_73.hex_da.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_short_column_bounds
import Theorems.hex_37.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_bootstrap
import Theorems.hex_bc.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_power_lt_length
import Theorems.hex_8b.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_power_upper
import Theorems.hex_83.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_two_power_upper
import Theorems.hex_57.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_low_charge_ratio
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
/-- The original quantitative bootstrap is discharged on the actual two short columns. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_short_corner_bootstrap {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isT : Bool)
    (hw1 : 0 < stationarityTotal Y.inputs 1) (hw2 : 0 < stationarityTotal Y.inputs 2)
    (hD : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)
    let R := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2)
    let Q := Y.shortCornerSize isT
    (23 / 25 : ℝ) < a ∧ 0 ≤ Q ∧ Q < 1 / 2 ∧
      1 - a ≤ R * Q ∧
      a * Q ^ (p - 2) ≤ ((283 / 200 : ℝ) * (p - 1)) * R ∧
      Q ^ p ≤ (((283 / 200 : ℝ) * (p - 1)) * R / (23 / 25 : ℝ)) ^ (p / (p - 2)) ∧
      Q ^ p < R := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
