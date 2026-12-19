-- Prove2me | Theorems.hex_35.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_low_one_t_ordered_domain
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_low_one_t_ordered_domain
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T03:32:16.72255+00:00
-- url     : https://prove2.me/theorems/3547bbac-662a-575b-a197-d5bf60535b4f
-- title:
--   exists_low_one_t_ordered_domain
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.SharpTriple.exists_low_one_t_ordered_domain.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/LowOneTOrderedDomain.lean; Git blob 0cabeb6ffc0dc6573f5f37d1ebfc6e395483112a; source SHA-256 13d1939d3b8ddb845df5b51e3dd854c791a90c5391825b2392cea4d08a03e3cb; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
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
import Theorems.hex_43.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_reindexed
import Theorems.hex_dc.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_length_drift_38
import Theorems.hex_6f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_complementary_input_sum_gt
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
/-- Every original one-T sharp triple supplies the exact ordered low length domain. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_low_one_t_ordered_domain {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (X : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal X.inputs m)
    (hT : X.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → X.IsDColumn m m)
    (hhead : stationarityTotal X.inputs k < X.pairUnit k k) :
    ∃ (e : Equiv.Perm (Fin 3)) (Y : SharpTriple p), e 2 = k ∧
      (∀ i m, Y.inputs i m = X.inputs (e i) (e m)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e i))) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (e i))) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      Y.IsDColumn 0 0 ∧ Y.IsDColumn 1 1 ∧ Y.IsTColumn 2 2 ∧
      stationarityTotal Y.inputs 2 < Y.pairUnit 2 2 ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ∈ Set.Ioc (0 : ℝ) 1) ∧
      1 < (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) ∧
      (∀ i, (4 / 25 : ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i))) ∧
      (∀ i, (19 / 50 : ℝ) * ((∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) - 1 - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) <
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
