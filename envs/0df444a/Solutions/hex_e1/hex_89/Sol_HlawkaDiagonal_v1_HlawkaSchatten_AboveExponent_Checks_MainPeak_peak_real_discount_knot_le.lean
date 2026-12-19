-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak.peak_real_discount_knot_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:43.321565+00:00
-- url     : https://prove2.me/submissions/58a94e0c-6691-44f5-9177-7785e417b184

import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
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
import Theorems.hex_35.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_floorKnotT_reciprocal
import Theorems.hex_c6.hex_09.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_mainKnot_exponent_identity
import Theorems.hex_d4.hex_b6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_peakKnotBeta_bounds
import Theorems.hex_58.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_beta_eq_power
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- Every original dyadic-looking rational datum is checked by ordinary exact integer/rational comparisons. -/
private theorem peak_knot_beta_upper (k : Fin 5) :
    1-(17/25:ℝ)^((curveKnotS k:ℝ)+1) ≤ (peakKnotBeta k:ℝ) := by
  have hb := peakKnotBeta_bounds k
  have hx0 : 0 ≤ 1-(peakKnotBeta k:ℝ) := by exact_mod_cast (sub_pos.mpr hb.2).le
  have hr : 0<(mainKnotR k:ℝ) := by exact_mod_cast (mainKnot_exponent_identity k).2
  have he : ((curveKnotS k:ℝ)+1)*(mainKnotR k:ℝ)=((mainKnotK k+mainKnotR k:ℕ):ℝ) := by
    fin_cases k <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, curveKnotS,mainKnotR,mainKnotK]
  suffices h : 1-(peakKnotBeta k:ℝ) ≤ (17/25:ℝ)^((curveKnotS k:ℝ)+1) by linarith only [h]
  apply (Real.rpow_le_rpow_iff hx0 (Real.rpow_nonneg (by norm_num) _) hr).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤17/25),he]
  simp only [Real.rpow_natCast]
  fin_cases k <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, peakKnotBeta,mainKnotK,mainKnotR]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor
/-- The actual original beta at each reciprocal knot is paid by the SAME recorded rational upper fence. -/
theorem _root_.solution (k : Fin 5) :
    peakDiscountBeta peakDiscountC (floorKnotT k) ≤ (peakKnotBeta k:ℝ) := by
  rw [peak_discount_beta_eq_power,floorKnotT_reciprocal]
  simpa only [one_div,inv_inv,add_comm] using peak_knot_beta_upper k
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
