-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:15:16.475741+00:00
-- url     : https://prove2.me/submissions/2fcc7d91-6bb2-4d58-9a0f-973591c6ac53

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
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
import Theorems.hex_f6.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cubic_envelope_half_contradiction
import Theorems.hex_ea.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pair_sum_div_input_le_envelope
import Theorems.hex_92.hex_eb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_scalarEnvelopeRoot_mono_exponent
import Theorems.hex_10.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpTriple_nonempty
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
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
/-- The same normalized envelope yields the exact cubic bound at every1<p<=3. -/
private theorem pair_sum_cubic_bound {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p) (hp3 : p ≤ 3)
    (x y z : ι → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hT : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) = 1) :
    let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ^ 3 ≤ 4 * (S ^ 3 + 1) := by
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z
  let P := pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < S := add_pos (add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)) (lpNorm_pos hp0 hz)
  have hP : 0 ≤ P := add_nonneg (add_nonneg (lpNorm_nonneg p _) (lpNorm_nonneg p _)) (lpNorm_nonneg p _)
  have henv := pair_sum_div_input_le_envelope hp x y z hx hy hz
  rw [hT] at henv
  have he := scalarEnvelopeRoot_mono_exponent hp0 hp3 (one_div_pos.mpr hS).le
  have hroot : P / (2 * S) ≤ scalarEnvelopeRoot 3 (1 / S) := by
    have htwice := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
    change P / S ≤ 2 * scalarEnvelopeRoot p (1 / S) at henv
    have heq : P / (2 * S) = (P / S) / 2 := by ring
    rw [heq]
    linarith only [henv, htwice]
  have hcubed := pow_le_pow_left₀ (div_nonneg hP (mul_pos (by norm_num) hS).le) hroot 3
  have hrootpow : scalarEnvelopeRoot 3 (1 / S) ^ 3 = (1 + (1 / S) ^ (3 : ℕ)) / 2 := by
    have h := Real.rpow_inv_natCast_pow (x := (1 + (1 / S) ^ (3 : ℕ)) / 2)
      (n := 3) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    convert! h using 1 <;> norm_num [scalarEnvelopeRoot, Real.rpow_natCast, one_div]
  rw [hrootpow, div_pow, mul_pow] at hcubed
  have hden : 0 < S ^ 3 := pow_pos hS 3
  have hscaled := mul_le_mul_of_nonneg_right hcubed hden.le
  have hleft : (P ^ 3 / ((2 : ℝ) ^ 3 * S ^ 3)) * S ^ 3 = P ^ 3 / 8 := by
    field_simp [hden.ne']
    ring
  have hright : ((1 + (1 / S) ^ (3 : ℕ)) / 2) * S ^ 3 = (S ^ 3 + 1) / 2 := by
    field_simp [hS.ne']
  rw [hleft, hright] at hscaled
  dsimp only
  nlinarith only [hscaled]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual sharp reciprocal exceeds one half throughout the original low interval. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    (1 / 2 : ℝ) < sharpReciprocal p := by
  obtain ⟨Y⟩ := sharpTriple_nonempty hp
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let P := pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hne (i : Fin 3) : Y.inputs i ≠ 0 := by
    intro h
    have hn := Y.input_pos i
    rw [h, lpNorm_zero (zero_lt_one.trans hp1)] at hn
    exact (lt_irrefl 0) hn
  have htotal : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0 + Y.inputs 1 + Y.inputs 2) = 1 := by
    simpa only [stationarityTotal, Fin.sum_univ_three] using Y.total_one
  have hcube := pair_sum_cubic_bound hp1 hp3 (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    (hne 0) (hne 1) (hne 2) htotal
  have hS3 : S ≤ 3 := by
    dsimp only [S, inputSizeSum]
    linarith only [Y.input_le_one 0, Y.input_le_one 1, Y.input_le_one 2]
  have hS : 1 < S := Y.input_sum_gt_one
  have hcost : P = (2 - sharpReciprocal p) * S + sharpReciprocal p := by
    have hh := Y.cost_eq
    rw [Y.total_one, mul_one] at hh
    exact hh
  by_contra hn
  have hl : sharpReciprocal p ≤ 1 / 2 := le_of_not_gt hn
  have hnonneg := mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hS).le
  have hP : (3 * S + 1) / 2 ≤ P := by nlinarith only [hcost, hnonneg]
  exact cubic_envelope_half_contradiction hS hS3 hP hcube
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
