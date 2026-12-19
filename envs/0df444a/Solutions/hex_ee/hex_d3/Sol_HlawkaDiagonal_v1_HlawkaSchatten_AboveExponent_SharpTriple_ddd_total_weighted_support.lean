-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.ddd_total_weighted_support
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:34:22.495899+00:00
-- url     : https://prove2.me/submissions/c3fc5904-4646-4197-bed7-6380e6fac977

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_6d.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_nonneg
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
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
open scoped BigOperators
private theorem head_ratio_linear {p a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    d ^ p * (a / d) ^ (p - 1) = d * a ^ (p - 1) := by
  have he : d ^ p = d * d ^ (p - 1) := by
    calc
      d ^ p = d ^ ((p - 1) + 1) := by congr 1; ring
      _ = d ^ (p - 1) * d := by rw [Real.rpow_add hd, Real.rpow_one]
      _ = d * d ^ (p - 1) := mul_comm _ _
  rw [Real.div_rpow ha hd.le, he]
  field_simp [(Real.rpow_pos_of_pos hd (p - 1)).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- The weighted total angular row is the ordinary support pairing. -/
private theorem SharpTriple.ddd_total_weighted_row {p : ℝ} (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hd : ∀ i, 0 < Y.pairUnit i i) :
    (∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows 0 i) =
      ∑ i, Y.pairUnit i i * stationarityTotal Y.inputs i ^ (p - 1) := by
  apply Finset.sum_congr rfl
  intro i _
  exact head_ratio_linear (hw i).le (hd i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- Holder support uses the same positive head vector and normalized total. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hd : ∀ i, 0 < Y.pairUnit i i) :
    (∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows 0 i) ≤
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (fun i : Fin 3 => Y.pairUnit i i) := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp0 : 0 < p := by linarith only [hp2]
  have hdn : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (fun i : Fin 3 => Y.pairUnit i i) := by
    apply lpNorm_pos hp0
    intro hz
    have hzero := congrFun hz 0
    exact (hd 0).ne' hzero
  have h := normSupportDefect_nonneg hp2 (fun i : Fin 3 => Y.pairUnit i i)
    (stationarityTotal Y.inputs) hdn (by rw [Y.total_one]; norm_num)
  unfold normSupportDefect at h
  rw [Y.total_one] at h
  simp only [div_one] at h
  have hg (i : Fin 3) : _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs i) =
      stationarityTotal Y.inputs i ^ (p - 1) := by
    rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
    simp only [_root_.HlawkaSchatten.signedPower, sign_pos (hw i), SignType.coe_one, one_mul, abs_of_pos (hw i)]
  simp_rw [hg] at h
  rw [Y.ddd_total_weighted_row hw hd]
  simpa only [mul_comm] using (sub_nonneg.mp h)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
