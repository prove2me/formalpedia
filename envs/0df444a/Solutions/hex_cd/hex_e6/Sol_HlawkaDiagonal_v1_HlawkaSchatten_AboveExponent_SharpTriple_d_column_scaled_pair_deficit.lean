-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.d_column_scaled_pair_deficit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:20:57.980569+00:00
-- url     : https://prove2.me/submissions/db266375-900b-4173-b444-a2a1b94fe6d8

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_f6.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_length_equations
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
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
/-- Each actual negative column forces a strict deficit of its scaled pair length. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    (2 - sharpReciprocal p) ^ (1 / (p - 1)) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) <
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) := by
  let A := 2 - sharpReciprocal p
  let alpha := A ^ (1 / (p - 1))
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent.trans hp]
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have halphaPow : alpha ^ (p - 1) = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hdom := Y.d_column_dominance hp i m hw hD
  have hsmall (j : Fin 3) : alpha * |Y.inputUnit j m| < Y.pairUnit i m := by
    apply (Real.rpow_lt_rpow_iff (mul_nonneg halpha.le (abs_nonneg _)) hdom.1.le hs).mp
    rw [Real.mul_rpow halpha.le (abs_nonneg _), halphaPow]
    exact hdom.2.2.1 j
  have heq := (Y.d_column_length_equations hp i m hw hD).2
  have hn := mul_lt_mul_of_pos_left (hsmall (projectionNext i)) (Y.input_pos (projectionNext i))
  have ht := mul_lt_mul_of_pos_left (hsmall (projectionPrev i)) (Y.input_pos (projectionPrev i))
  change alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) < _
  apply (mul_lt_mul_iff_left₀ hdom.1).mp
  have he : (alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)) * Y.pairUnit i m =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) * (alpha * |Y.inputUnit (projectionNext i) m|) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) * (alpha * |Y.inputUnit (projectionPrev i) m|) := by
    rw [heq]
    field_simp [hdom.1.ne']
    <;> ring
  rw [he]
  nlinarith only [hn, ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
