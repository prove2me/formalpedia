-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.ddd_total_sum_lt_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:38:54.377061+00:00
-- url     : https://prove2.me/submissions/7f1e6781-b2fe-422b-985e-7d6caf69474d

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_6c.hex_b2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_DDDAngularAlgebra
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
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
import Theorems.hex_92.hex_cf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_angular_budget
import Theorems.hex_62.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_charged_ratios_lt_one
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_7b.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_power_rows_mass
import Theorems.hex_ee.hex_d3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_total_weighted_support
import Theorems.hex_51.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_head_power_domains
import Theorems.hex_41.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_head_mass_lower
import Theorems.hex_6b.hex_b7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_total_row_sum_lt_five_halves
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
open scoped BigOperators
private theorem actual_charged {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hD : ∀ i, Y.IsDColumn i i)
    (h : Fin 4) (i : Fin 3) :
    dddCharges (sharpReciprocal p) h * Y.dddPowerRows h i ≤ 1 := by
  have hc := Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)
  fin_cases h
  · exact hc.1.le
  · exact (hc.2 0).le
  · exact (hc.2 1).le
  · exact (hc.2 2).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
private theorem actual_budget {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hD : ∀ i, Y.IsDColumn i i)
    (i : Fin 3) :
    (∑ h : Fin 4, dddCharges (sharpReciprocal p) h * Y.dddPowerRows h i) = 2 := by
  have hh := Y.d_column_angular_budget hp i i (hw i) (hD i)
  convert hh using 1 <;>
    simp [dddCharges, SharpTriple.dddPowerRows, SharpTriple.columnTotalRatio,
      SharpTriple.columnAbsRatio, Fin.sum_univ_succ, Fin.sum_univ_three] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- The same actual diagonal heads have the quantitative mass used in the length proof. -/
private theorem SharpTriple.ddd_head_mass {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) :
    3 - sharpReciprocal p ≤ ∑ i, Y.pairUnit i i ^ p := by
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ hs).mpr (by linarith)
  have hd (i : Fin 3) : 0 < Y.pairUnit i i :=
    (Y.d_column_dominance hp i i (hw i) (hD i)).1
  apply ddd_head_mass_lower hl.1.le hl.2.le hq
    (fun i => Y.pairUnit i i ^ p) Y.dddPowerRows
  · intro i
    exact (Real.rpow_pos_of_pos (hd i) p).le
  · intro h i
    fin_cases h
    · exact Real.rpow_nonneg (div_nonneg (hw i).le (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
  · exact actual_charged hp Y hw hD
  · exact actual_budget hp Y hw hD
  · exact Y.ddd_power_rows_mass hp hw hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- The quantitative total-row bound is retained for the peak proof. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) : (∑ i, Y.dddPowerRows 0 i) < 5 / 2 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd (i : Fin 3) : 0 < Y.pairUnit i i :=
    (Y.d_column_dominance hp i i (hw i) (hD i)).1
  apply ddd_total_row_sum_lt_five_halves hp (sharpReciprocal_pos_and_lt_one hp).1
    (fun i => Y.pairUnit i i ^ p) (Y.dddPowerRows 0)
    (fun i => (Y.head_power_domains hp0 i (hd i)).1)
    (fun i => (Y.head_power_domains hp0 i (hd i)).2)
    (Y.ddd_head_mass hp hw hD) (actual_charged hp Y hw hD 0)
  simpa only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Real.norm_eq_abs, abs_of_pos (hd _)] using
    Y.ddd_total_weighted_support hp hw hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
