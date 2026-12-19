-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_two_d_parameter_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:59:28.608007+00:00
-- url     : https://prove2.me/submissions/e6305c34-8e0b-4495-8d7d-788b475c780a

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_74.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_LowAngularParameterPayment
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
import Theorems.hex_ed.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_one_sided_parameter_reserve
import Theorems.hex_8d.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_angular_parameter_excess_capped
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
/-- Each actual D column has exactly its original capped share of the primed angular correction. -/
private theorem SharpTriple.main_d_parameter_excess_bound {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0 < stationarityTotal Y.inputs i)
    (hD : Y.IsDColumn i i) {ell' D : ℝ} (hprime : sharpReciprocal p ≤ ell')
    (hweight : D ∈ Set.Icc (0 : ℝ) (1 / (p - 1))) :
    D * Y.primedDExcess ell' i ≤ (ell' - sharpReciprocal p) *
      (2 * (1 - sharpReciprocal p) / ((p - 1) * (2 - sharpReciprocal p) * sharpReciprocal p)) := by
  let s := p - 1
  let ell := sharpReciprocal p
  let y := Y.columnTotalRatio i i ^ s
  let z := ∑ j, Y.columnAbsRatio i i j ^ s
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hell := sharpReciprocal_pos_and_lt_one hp
  have hraw := Y.d_column_angular_budget hp i i hw hD
  have hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * (0 : ℝ) := by
    simpa only [ell, y, z, s, SharpTriple.columnTotalRatio, SharpTriple.columnAbsRatio,
    mul_zero, add_zero] using hraw
  have hyraw := (Y.d_column_charged_ratios_lt_one hp i i hw hD).1
  have hy : y ≤ 1 / ell := by
    apply (le_div_iff₀ hell.1).mpr
    change ell * y < 1 at hyraw
    nlinarith only [hyraw]
  have hh := angular_parameter_excess_capped hs hell hprime hy hweight hbudget
  simpa only [SharpTriple.primedDExcess, mul_zero, add_zero] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Both actual D corrections are paid by the original low input-sum reserve at the SAME sharp triple. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw0 : 0 < stationarityTotal Y.inputs 0) (hw1 : 0 < stationarityTotal Y.inputs 1)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) {ell' D0 D1 : ℝ}
    (hprime : sharpReciprocal p ≤ ell')
    (hweight0 : D0 ∈ Set.Icc (0 : ℝ) (1 / (p - 1)))
    (hweight1 : D1 ∈ Set.Icc (0 : ℝ) (1 / (p - 1))) :
    D0 * Y.primedDExcess ell' 0 + D1 * Y.primedDExcess ell' 1 ≤
      (ell' - sharpReciprocal p) *
        (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have h0 := Y.main_d_parameter_excess_bound hp 0 hw0 hD0 hprime hweight0
  have h1 := Y.main_d_parameter_excess_bound hp 1 hw1 hD1 hprime hweight1
  have hres := Y.low_one_sided_parameter_reserve hp hp3
  have hpaid := mul_le_mul_of_nonneg_left hres (sub_nonneg.mpr hprime)
  simp only [div_eq_mul_inv] at h0 h1 hpaid ⊢
  nlinarith only [h0, h1, hpaid]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
