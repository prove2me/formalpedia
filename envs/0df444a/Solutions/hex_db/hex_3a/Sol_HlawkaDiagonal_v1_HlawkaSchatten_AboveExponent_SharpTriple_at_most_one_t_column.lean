-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.at_most_one_t_column
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:22:31.009483+00:00
-- url     : https://prove2.me/submissions/fb623cde-ad40-43d8-9e98-b94d1427d382

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_3b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_ScalarBregman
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_76.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_common_positive_pair_of_two_t
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_b8.hex_36.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_inversePower_cost
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_d2.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_rpow_div_pred
import Theorems.hex_fc.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_zero
import Theorems.hex_aa.hex_35.Thm_HlawkaDiagonal_v1_HlawkaSchatten_scalarBregman_nonneg
import Theorems.hex_94.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictConvexOn_abs_rpow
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
private theorem gradient_pos (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_neg (p x : ℝ) (hx : x < 0) :
    _root_.HlawkaSchatten.powerGradient p x = -|x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem abs_gradient {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| = |x| ^ (p - 1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [gradient_neg p x hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  · subst x
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [gradient_pos p x hx, abs_of_pos hx,
      abs_of_nonneg (Real.rpow_nonneg hx.le _)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem conjugate_product {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [(sub_pos.mpr hp).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_dual_power {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| ^ (p / (p - 1)) = |x| ^ p := by
  rw [abs_gradient hp, ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_power_sum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : ∑ m : Fin 3, |v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v| ^ p = 1 := by
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.inputUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.input_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.pairUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.pair_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem total_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) :
    ∑ m : Fin 3, |stationarityTotal Y.inputs m| ^ p = 1 := by
  have h := lpNorm_rpow hp (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  simpa only [Real.norm_eq_abs] using h.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_unit_support_le {p : ℝ} (hp : 1 < p) (B w : Fin 3 → ℝ)
    (hB : ∀ m, 0 < B m) (hw : ∀ m, 0 < w m)
    (hBp : ∑ m, B m ^ p = 1) (hwp : ∑ m, w m ^ p = 1) :
    (∑ m, B m * w m ^ (p - 1)) ≤ 1 := by
  have hpoint (m : Fin 3) : B m * w m ^ (p - 1) ≤
      B m ^ p / p + (1 - 1 / p) * w m ^ p := by
    have h := scalarBregman_nonneg hp (B m) (w m)
    unfold scalarBregman _root_.HlawkaSchatten.powerPotential at h
    rw [abs_of_pos (hB m), abs_of_pos (hw m), gradient_pos p _ (hw m)] at h
    have he : w m ^ (p - 1) * w m = w m ^ p := by
      calc
        _ = w m ^ ((p - 1) + 1) := by rw [Real.rpow_add (hw m), Real.rpow_one]
        _ = w m ^ p := by congr 1; ring
    calc
      _ ≤ B m ^ p / p - w m ^ p / p + w m ^ p := by nlinarith only [h, he]
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hpoint m)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hBp, hwp,
    one_mul, mul_one, add_sub_cancel] using hsum
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem signed_cost_impossible {s A l C a b : ℝ} (hs : 1 < s)
    (hl0 : 0 < l) (hl1 : l < 1) (hA : A = 2 - l)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hC : C ≤ 1)
    (W x y r : Fin 3 → ℝ) (hW : ∀ c, 0 ≤ W c) (hWsum : ∑ c, W c = 1)
    (hx : ∀ c, 0 < x c) (hy : ∀ c, 0 < y c)
    (hmean : ∀ c, a * x c + b * y c = C)
    (hcase : ∀ c, (0 < r c ∧ r c < 1 ∧ x c ≤ 1 ∧ y c ≤ 1) ∨
      (0 ≤ r c ∧ r c ≤ 1 ∧ 0 < x c ^ s - r c ∧ 0 < y c ^ s - r c) ∨ r c < 0)
    (hxmoment : ∑ c, W c * x c ^ (s + 1) = A ^ ((s + 1) / s))
    (hymoment : ∑ c, W c * y c ^ (s + 1) = A ^ ((s + 1) / s))
    (hxres : ∑ c, W c * |x c ^ s - r c| ^ ((s + 1) / s) = 1)
    (hyres : ∑ c, W c * |y c ^ s - r c| ^ ((s + 1) / s) = 1)
    (htotal : ∑ c, W c * |1 - r c| ^ ((s + 1) / s) = l ^ ((s + 1) / s))
    (hEr : 0 ≤ ∑ c, W c * r c) : False := by
  let q := (s + 1) / s
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hq : 1 < q := (lt_div_iff₀ hs0).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpoint (c : Fin 3) :
      W c * (a * (x c ^ (s + 1) - |x c ^ s - r c| ^ q) +
        b * (y c ^ (s + 1) - |y c ^ s - r c| ^ q)) ≤
      W c * (1 - |1 - r c| ^ q + q * (C - 1) * r c) := by
    have hc := weighted_inversePower_cost hs ha hb hab (hx c) (hy c)
      (by rw [hmean c]; exact hC) (hcase c)
    rw [hmean c] at hc
    exact mul_le_mul_of_nonneg_left hc (hW c)
  have hsum :
      a * ((∑ c, W c * x c ^ (s + 1)) - ∑ c, W c * |x c ^ s - r c| ^ q) +
        b * ((∑ c, W c * y c ^ (s + 1)) - ∑ c, W c * |y c ^ s - r c| ^ q) ≤
      (∑ c, W c) - (∑ c, W c * |1 - r c| ^ q) +
        q * (C - 1) * (∑ c, W c * r c) := by
    calc
      _ = ∑ c, (a * (W c * x c ^ (s + 1) - W c * |x c ^ s - r c| ^ q) +
          b * (W c * y c ^ (s + 1) - W c * |y c ^ s - r c| ^ q)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      _ = ∑ c, W c * (a * (x c ^ (s + 1) - |x c ^ s - r c| ^ q) +
          b * (y c ^ (s + 1) - |y c ^ s - r c| ^ q)) := by
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ ≤ ∑ c, W c * (1 - |1 - r c| ^ q + q * (C - 1) * r c) :=
        Finset.sum_le_sum (fun c _ => hpoint c)
      _ = ∑ c, (W c - W c * |1 - r c| ^ q + q * (C - 1) * (W c * r c)) := by
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hxmoment, hymoment, hxres, hyres, hWsum, htotal] at hsum
  have he : a * (A ^ q - 1) + b * (A ^ q - 1) = A ^ q - 1 := by
    rw [← add_mul, hab, one_mul]
  rw [he] at hsum
  have hterm : q * (C - 1) * (∑ c, W c * r c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hq0.le (sub_nonpos.mpr hC)) hEr
  have hA0 : 0 < A := by rw [hA]; linarith
  have hne : A ≠ l := by rw [hA]; linarith
  have hstrict := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ A) (Set.mem_univ l) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hmid : (1 / 2 : ℝ) * A + (1 / 2 : ℝ) * l = 1 := by rw [hA]; ring
  simp only [smul_eq_mul, hmid, abs_one, Real.one_rpow,
    abs_of_pos hA0, abs_of_pos hl0] at hstrict
  nlinarith only [hsum, hterm, hstrict]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem root_power {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (t ^ (1 / s)) ^ s = t := by
  rw [← Real.rpow_mul ht, one_div_mul_cancel hs.ne', Real.rpow_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem scaled_ratio_power {s A U B : ℝ} (hs : 0 < s)
    (hA : 0 < A) (hU : 0 ≤ U) (hB : 0 < B) :
    (A ^ (1 / s) * U / B) ^ s = A * U ^ s / B ^ s := by
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hA.le _) hU) hB.le,
    Real.mul_rpow (Real.rpow_nonneg hA.le _) hU, root_power hs hA.le]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_gradient_shift {p A l U V B w : ℝ} (hp : 1 < p)
    (hA : 0 < A) (hU : 0 < U) (hB : 0 < B) (hw : 0 < w)
    (hstat : A * _root_.HlawkaSchatten.powerGradient p U = _root_.HlawkaSchatten.powerGradient p V + _root_.HlawkaSchatten.powerGradient p B -
      l * _root_.HlawkaSchatten.powerGradient p w) :
    (A ^ (1 / (p - 1)) * U / B) ^ (p - 1) - (1 - l * (w / B) ^ (p - 1)) =
      _root_.HlawkaSchatten.powerGradient p V / B ^ (p - 1) := by
  rw [gradient_pos p _ hU, gradient_pos p _ hB, gradient_pos p _ hw] at hstat
  rw [scaled_ratio_power (sub_pos.mpr hp) hA hU.le hB,
    Real.div_rpow hw.le hB.le]
  field_simp [(Real.rpow_pos_of_pos hB (p - 1)).ne']
  nlinarith only [hstat]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_input_moment {p A U B : ℝ} (_hp : 1 < p)
    (hA : 0 < A) (hU : 0 < U) (hB : 0 < B) :
    B ^ p * (A ^ (1 / (p - 1)) * U / B) ^ p = A ^ (p / (p - 1)) * U ^ p := by
  have hroot : (A ^ (1 / (p - 1))) ^ p = A ^ (p / (p - 1)) := by
    rw [← Real.rpow_mul hA.le]
    congr 1
    ring
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hA.le _) hU.le) hB.le,
    Real.mul_rpow (Real.rpow_nonneg hA.le _) hU.le, hroot]
  field_simp [(Real.rpow_pos_of_pos hB p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_shift_moment {p V B : ℝ} (hp : 1 < p) (hB : 0 < B) :
    B ^ p * |_root_.HlawkaSchatten.powerGradient p V / B ^ (p - 1)| ^ (p / (p - 1)) = |V| ^ p := by
  have hd : (B ^ (p - 1)) ^ (p / (p - 1)) = B ^ p := by
    rw [← Real.rpow_mul hB.le, conjugate_product hp]
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hB (p - 1)),
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hB.le _), gradient_dual_power hp, hd]
  field_simp [(Real.rpow_pos_of_pos hB p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_total_moment {p l w B : ℝ} (hp : 1 < p)
    (hl : 0 < l) (hw : 0 < w) (hB : 0 < B) :
    B ^ p * |l * (w / B) ^ (p - 1)| ^ (p / (p - 1)) = l ^ (p / (p - 1)) * w ^ p := by
  have hratio : 0 < w / B := div_pos hw hB
  rw [abs_of_pos (mul_pos hl (Real.rpow_pos_of_pos hratio _)),
    Real.mul_rpow hl.le (Real.rpow_nonneg hratio.le _),
    ← Real.rpow_mul hratio.le, conjugate_product hp, Real.div_rpow hw.le hB.le]
  field_simp [(Real.rpow_pos_of_pos hB p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_mean_point {p l w B : ℝ} (hp : 1 < p)
    (hw : 0 < w) (hB : 0 < B) :
    B ^ p * (1 - l * (w / B) ^ (p - 1)) = B ^ p - l * B * w ^ (p - 1) := by
  rw [Real.div_rpow hw.le hB.le]
  calc
    _ = B ^ p - l * w ^ (p - 1) * (B ^ p / B ^ (p - 1)) := by ring
    _ = _ := by rw [rpow_div_pred hp hB.le]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  rw [ht, sum_cyclic (fun r => Y.inputs r m) i]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem two_row_stationarity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k m : Fin 3) :
    (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit (projectionNext k) m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) m) + _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) -
          sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) ∧
      (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit (projectionPrev k) m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) m) + _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) -
          sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by
  constructor
  · have h := Y.stationarity hp (projectionNext k) m
    fin_cases k <;>
      simp [SharpTriple.inputUnit, SharpTriple.pairUnit, projectionNext, projectionPrev] at h ⊢ <;>
        linarith only [h]
  · have h := Y.stationarity hp (projectionPrev k) m
    fin_cases k <;>
      simp [SharpTriple.inputUnit, SharpTriple.pairUnit, projectionNext, projectionPrev] at h ⊢ <;>
        linarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem positive_pair_entry {p : ℝ} (Y : SharpTriple p) (c : Fin 3)
    (hpos : ∀ i : Fin 3, 0 < Y.inputs i c) (i : Fin 3) : 0 < Y.pairUnit i c := by
  unfold SharpTriple.pairUnit
  apply div_pos _ (Y.pair_pos i)
  rw [pair_entries]
  exact add_pos (hpos _) (hpos _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The aligned actual sharp triple has at most one positive T column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hlabel : ∀ m : Fin 3, Y.HasColumnLabel m m) :
    ∀ m n : Fin 3, Y.IsTColumn m m → Y.IsTColumn n n → m = n := by
  classical
  intro m n hm hn
  by_contra hmn
  obtain ⟨k, hpositive, hlength⟩ := Y.exists_common_positive_pair_of_two_t hp hw hlabel m n hmn hm hn
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let s := p - 1
  let q := (s + 1) / s
  let l := sharpReciprocal p
  let A := 2 - l
  let α := A ^ (1 / s)
  let ni := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext k))
  let nj := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev k))
  let P := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs k)
  let a := ni / (ni + nj)
  let b := nj / (ni + nj)
  let C := α * P / (ni + nj)
  let B : Fin 3 → ℝ := fun c => Y.pairUnit k c
  let w : Fin 3 → ℝ := fun c => stationarityTotal Y.inputs c
  let x : Fin 3 → ℝ := fun c => α * Y.inputUnit (projectionNext k) c / B c
  let y : Fin 3 → ℝ := fun c => α * Y.inputUnit (projectionPrev k) c / B c
  let r : Fin 3 → ℝ := fun c => 1 - l * (w c / B c) ^ s
  let W : Fin 3 → ℝ := fun c => B c ^ p
  have hs : 1 < s := by dsimp only [s]; linarith
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsp : s + 1 = p := by dsimp only [s]; ring
  have hq : q = p / (p - 1) := by dsimp only [q]; rw [hsp]
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hl1 : l < 1 := (sharpReciprocal_pos_and_lt_one hp).2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hα : 0 < α := Real.rpow_pos_of_pos hA _
  have hni : 0 < ni := Y.input_pos _
  have hnj : 0 < nj := Y.input_pos _
  have hN : 0 < ni + nj := add_pos hni hnj
  have ha : 0 < a := div_pos hni hN
  have hb : 0 < b := div_pos hnj hN
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, div_self hN.ne']
  have hC : C ≤ 1 := (div_le_one hN).mpr hlength
  have hUi (c : Fin 3) : 0 < Y.inputUnit (projectionNext k) c :=
    div_pos (hpositive c).1 (Y.input_pos _)
  have hUj (c : Fin 3) : 0 < Y.inputUnit (projectionPrev k) c :=
    div_pos (hpositive c).2 (Y.input_pos _)
  have hB (c : Fin 3) : 0 < B c := by
    unfold B SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos k)
    rw [pair_entries]
    exact add_pos (hpositive c).1 (hpositive c).2
  have hx (c : Fin 3) : 0 < x c := div_pos (mul_pos hα (hUi c)) (hB c)
  have hy (c : Fin 3) : 0 < y c := div_pos (mul_pos hα (hUj c)) (hB c)
  have hW (c : Fin 3) : 0 ≤ W c := Real.rpow_nonneg (hB c).le _
  have hWsum : ∑ c, W c = 1 := by
    have h := pair_power_sum hp0 Y k
    change (∑ c, |B c| ^ p) = 1 at h
    change (∑ c, B c ^ p) = 1
    simpa only [abs_of_pos (hB _)] using h
  have hwpsum : ∑ c, w c ^ p = 1 := by
    have h := total_power_sum hp0 Y
    simpa only [abs_of_pos (hw _)] using h
  have hpairid (c : Fin 3) : P * B c =
      ni * Y.inputUnit (projectionNext k) c + nj * Y.inputUnit (projectionPrev k) c := by
    rw [unit_product, unit_product]
    dsimp only [P, B, SharpTriple.pairUnit]
    rw [mul_div_cancel₀ _ (Y.pair_pos k).ne', pair_entries]
  have hmean (c : Fin 3) : a * x c + b * y c = C := by
    dsimp only [a, b, x, y, C]
    calc
      _ = α * (ni * Y.inputUnit (projectionNext k) c +
          nj * Y.inputUnit (projectionPrev k) c) / ((ni + nj) * B c) := by
        field_simp [hN.ne', (hB c).ne']
      _ = α * (P * B c) / ((ni + nj) * B c) := by rw [hpairid c]
      _ = _ := by field_simp [hN.ne', (hB c).ne']
  have hshiftx (c : Fin 3) : x c ^ s - r c =
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) c) / B c ^ s :=
    normalized_gradient_shift hp1 hA (hUi c) (hB c) (hw c)
      (two_row_stationarity hp Y k c).1
  have hshifty (c : Fin 3) : y c ^ s - r c =
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) c) / B c ^ s :=
    normalized_gradient_shift hp1 hA (hUj c) (hB c) (hw c)
      (two_row_stationarity hp Y k c).2
  have hr1 (c : Fin 3) : r c < 1 := by
    have h := mul_pos hl0 (Real.rpow_pos_of_pos (div_pos (hw c) (hB c)) s)
    dsimp only [r]
    linarith
  have hcase (c : Fin 3) : (0 < r c ∧ r c < 1 ∧ x c ≤ 1 ∧ y c ≤ 1) ∨
      (0 ≤ r c ∧ r c ≤ 1 ∧ 0 < x c ^ s - r c ∧ 0 < y c ^ s - r c) ∨ r c < 0 := by
    rcases hlabel c with hD | hT
    · have hck : c = k := by
        rcases index_cases k c with he | he | he
        · exact he
        · have hpos := (hpositive c).1
          rw [he] at hD hpos
          linarith [hD.1]
        · have hpos := (hpositive c).2
          rw [he] at hD hpos
          linarith [hD.1]
      have hDk : Y.IsDColumn k c := by simpa only [hck] using hD
      have hdom := Y.d_column_dominance hp k c (hw c) hDk
      have hz : l * (w c / B c) ^ s < 1 := by
        rw [Real.div_rpow (hw c).le (hB c).le, ← mul_div_assoc]
        exact (div_lt_one (Real.rpow_pos_of_pos (hB c) s)).mpr hdom.2.1
      have hxlt : x c < 1 := by
        apply (Real.rpow_lt_rpow_iff (hx c).le zero_le_one hs0).mp
        rw [Real.one_rpow, scaled_ratio_power hs0 hA (hUi c).le (hB c)]
        apply (div_lt_one (Real.rpow_pos_of_pos (hB c) s)).mpr
        have h := hdom.2.2.1 (projectionNext k)
        rw [abs_of_pos (hUi c)] at h
        exact h
      have hylt : y c < 1 := by
        apply (Real.rpow_lt_rpow_iff (hy c).le zero_le_one hs0).mp
        rw [Real.one_rpow, scaled_ratio_power hs0 hA (hUj c).le (hB c)]
        apply (div_lt_one (Real.rpow_pos_of_pos (hB c) s)).mpr
        have h := hdom.2.2.1 (projectionPrev k)
        rw [abs_of_pos (hUj c)] at h
        exact h
      exact Or.inl ⟨by dsimp only [r]; linarith, hr1 c, hxlt.le, hylt.le⟩
    · by_cases hr : r c < 0
      · exact Or.inr (Or.inr hr)
      · refine Or.inr (Or.inl ⟨le_of_not_gt hr, (hr1 c).le, ?_, ?_⟩)
        · rw [hshiftx c, gradient_pos p _ (positive_pair_entry Y c hT.1 _)]
          exact div_pos (Real.rpow_pos_of_pos (positive_pair_entry Y c hT.1 _) _)
            (Real.rpow_pos_of_pos (hB c) s)
        · rw [hshifty c, gradient_pos p _ (positive_pair_entry Y c hT.1 _)]
          exact div_pos (Real.rpow_pos_of_pos (positive_pair_entry Y c hT.1 _) _)
            (Real.rpow_pos_of_pos (hB c) s)
  have hxmoment : ∑ c, W c * x c ^ (s + 1) = A ^ q := by
    have he (c : Fin 3) : W c * x c ^ (s + 1) =
        A ^ q * |Y.inputUnit (projectionNext k) c| ^ p := by
      rw [hsp, hq, abs_of_pos (hUi c)]
      exact normalized_input_moment hp1 hA (hUi c) (hB c)
    simp only [he, ← Finset.mul_sum, input_power_sum hp0 Y, mul_one]
  have hymoment : ∑ c, W c * y c ^ (s + 1) = A ^ q := by
    have he (c : Fin 3) : W c * y c ^ (s + 1) =
        A ^ q * |Y.inputUnit (projectionPrev k) c| ^ p := by
      rw [hsp, hq, abs_of_pos (hUj c)]
      exact normalized_input_moment hp1 hA (hUj c) (hB c)
    simp only [he, ← Finset.mul_sum, input_power_sum hp0 Y, mul_one]
  have hxres : ∑ c, W c * |x c ^ s - r c| ^ q = 1 := by
    have he (c : Fin 3) : W c * |x c ^ s - r c| ^ q =
        |Y.pairUnit (projectionPrev k) c| ^ p := by
      rw [hshiftx c, hq]
      exact normalized_shift_moment hp1 (hB c)
    simp only [he, pair_power_sum hp0 Y]
  have hyres : ∑ c, W c * |y c ^ s - r c| ^ q = 1 := by
    have he (c : Fin 3) : W c * |y c ^ s - r c| ^ q =
        |Y.pairUnit (projectionNext k) c| ^ p := by
      rw [hshifty c, hq]
      exact normalized_shift_moment hp1 (hB c)
    simp only [he, pair_power_sum hp0 Y]
  have htotal : ∑ c, W c * |1 - r c| ^ q = l ^ q := by
    have he (c : Fin 3) : W c * |1 - r c| ^ q = l ^ q * w c ^ p := by
      have hr : 1 - r c = l * (w c / B c) ^ s := by dsimp only [r]; ring
      rw [hr, hq]
      exact normalized_total_moment hp1 hl0 (hw c) (hB c)
    simp only [he, ← Finset.mul_sum, hwpsum, mul_one]
  have hEr : 0 ≤ ∑ c, W c * r c := by
    have he (c : Fin 3) : W c * r c = W c - l * (B c * w c ^ s) := by
      have h := normalized_mean_point (l := l) hp1 (hw c) (hB c)
      convert! h using 1 <;> ring
    have hsum : (∑ c, W c * r c) = 1 - l * (∑ c, B c * w c ^ s) := by
      simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hWsum]
    have hsupport := sum_unit_support_le hp1 B w hB hw hWsum hwpsum
    have hmul := mul_le_mul_of_nonneg_left hsupport hl0.le
    rw [hsum]
    nlinarith only [hmul, hl1]
  exact signed_cost_impossible hs hl0 hl1 rfl ha hb hab hC W x y r hW hWsum hx hy
    hmean hcase hxmoment hymoment hxres hyres htotal hEr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
