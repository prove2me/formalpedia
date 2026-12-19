-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_inversePower_shift
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:43.966506+00:00
-- url     : https://prove2.me/submissions/8daac758-e551-4bf4-bd31-3ae57751287c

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
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_c3.hex_c1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_signedPower_neg
import Theorems.hex_8c.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_signedPower_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem root_power {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (t ^ (1 / s)) ^ s = t := by
  rw [← Real.rpow_mul ht, one_div_mul_cancel hs.ne', Real.rpow_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem signedPower_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    _root_.HlawkaSchatten.signedPower r t = t ^ r := by
  rcases eq_or_lt_of_le ht with he | hp
  · subst t
    simp only [signedPower_zero, Real.zero_rpow hr.ne']
  · simp only [_root_.HlawkaSchatten.signedPower, sign_pos hp, SignType.coe_one, one_mul, abs_of_pos hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_eq {s a b c : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : a ^ s + b ^ s = c ^ s) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![a, b] : Fin 2 → ℝ) = c := by
  apply (Real.rpow_left_inj (lpNorm_nonneg _ _) hc hs.ne').mp
  rw [lpNorm_rpow hs]
  simpa only [Fin.sum_univ_two, Real.norm_eq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_of_nonneg ha, abs_of_nonneg hb] using hp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_first {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![a, 0] : Fin 2 → ℝ) = a :=
  norm_two_eq hs ha le_rfl ha (by rw [Real.zero_rpow hs.ne', add_zero])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_second {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![0, b] : Fin 2 → ℝ) = b :=
  norm_two_eq hs le_rfl hb hb (by rw [Real.zero_rpow hs.ne', zero_add])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_le_sum {s a b : ℝ} (hs : 1 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![a, b] : Fin 2 → ℝ) ≤ a + b := by
  have he : (![a, 0] : Fin 2 → ℝ) + ![0, b] = ![a, b] := by
    ext i
    fin_cases i <;> simp
  have h := lpNorm_add hs.le (![a, 0] : Fin 2 → ℝ) ![0, b]
  rw [he, norm_two_first (zero_lt_one.trans hs) ha,
    norm_two_second (zero_lt_one.trans hs) hb] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_increment {s a b c : ℝ} (hs : 1 < s)
    (hac : a ≤ c) (_hb : 0 ≤ b) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![c, b] : Fin 2 → ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![a, b] : Fin 2 → ℝ) + (c - a) := by
  have he : (![a, b] : Fin 2 → ℝ) + ![c - a, 0] = ![c, b] := by
    ext i
    fin_cases i <;> simp
  have h := lpNorm_add hs.le (![a, b] : Fin 2 → ℝ) ![c - a, 0]
  rw [he, norm_two_first (zero_lt_one.trans hs) (sub_nonneg.mpr hac)] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem norm_two_mean {s a b x y c : ℝ} (hs : 1 < s)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![a * x + b * y, c] : Fin 2 → ℝ) ≤
      a * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![x, c] : Fin 2 → ℝ) + b * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![y, c] : Fin 2 → ℝ) := by
  have he : a • (![x, c] : Fin 2 → ℝ) + b • ![y, c] = ![a * x + b * y, c] := by
    ext i
    fin_cases i
    · change a * x + b * y = a * x + b * y
      rfl
    · change a * c + b * c = c
      calc
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
  have h := lpNorm_add hs.le (a • (![x, c] : Fin 2 → ℝ)) (b • ![y, c])
  rw [he, lpNorm_smul (zero_lt_one.trans hs), lpNorm_smul (zero_lt_one.trans hs),
    abs_of_pos ha, abs_of_pos hb] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The shifted inverse-power bound, including endpoints and the zero crossing. -/
private theorem inversePower_shift_le {s x b : ℝ} (hs : 1 < s)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    _root_.HlawkaSchatten.signedPower (1 / s) (x ^ s - b) ≤ (1 - b) ^ (1 / s) + x - 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < 1 / s := one_div_pos.mpr hs0
  let d := b ^ (1 / s)
  let c := (1 - b) ^ (1 / s)
  have hd : 0 ≤ d := Real.rpow_nonneg hb0 _
  have hc : 0 ≤ c := Real.rpow_nonneg (sub_nonneg.mpr hb1) _
  have hdp : d ^ s = b := root_power hs0 hb0
  have hcp : c ^ s = 1 - b := root_power hs0 (sub_nonneg.mpr hb1)
  have hxp : x ^ s ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hx0 hx1 hs0.le
  by_cases hxb : b ≤ x ^ s
  · let z := (x ^ s - b) ^ (1 / s)
    have hz : 0 ≤ z := Real.rpow_nonneg (sub_nonneg.mpr hxb) _
    have hzp : z ^ s = x ^ s - b := root_power hs0 (sub_nonneg.mpr hxb)
    have hzx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![z, d] : Fin 2 → ℝ) = x :=
      norm_two_eq hs0 hz hd hx0 (by rw [hzp, hdp]; ring)
    have hc1 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![c, d] : Fin 2 → ℝ) = 1 :=
      norm_two_eq hs0 hc hd zero_le_one (by rw [hcp, hdp, Real.one_rpow]; ring)
    have hzc : z ≤ c := Real.rpow_le_rpow (sub_nonneg.mpr hxb) (by linarith) hr.le
    have ht := norm_two_increment hs hzc hd
    rw [hzx, hc1] at ht
    rw [signedPower_nonneg hr (sub_nonneg.mpr hxb)]
    change z ≤ c + x - 1
    linarith
  · have hbx : 0 < b - x ^ s := sub_pos.mpr (lt_of_not_ge hxb)
    let z := (b - x ^ s) ^ (1 / s)
    have hz : 0 ≤ z := Real.rpow_nonneg hbx.le _
    have hzp : z ^ s = b - x ^ s := root_power hs0 hbx.le
    have hxd : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![x, z] : Fin 2 → ℝ) = d :=
      norm_two_eq hs0 hx0 hz hd (by rw [hzp, hdp]; ring)
    have hdc : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![d, c] : Fin 2 → ℝ) = 1 :=
      norm_two_eq hs0 hd hc zero_le_one (by rw [hdp, hcp, Real.one_rpow]; ring)
    have h1 := norm_two_le_sum hs hx0 hz
    have h2 := norm_two_le_sum hs hd hc
    rw [hxd] at h1
    rw [hdc] at h2
    rw [show x ^ s - b = -(b - x ^ s) by ring, signedPower_neg,
      signedPower_nonneg hr hbx.le]
    change -z ≤ c + x - 1
    linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The weighted signed inverse-power comparison for each of the actual D/T alternatives. -/
theorem _root_.solution {s a b x y r u : ℝ} (hs : 1 < s)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hC : a * x + b * y ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hcase : (0 < r ∧ r < 1 ∧ x ≤ 1 ∧ y ≤ 1) ∨
      (0 ≤ r ∧ r ≤ 1 ∧ 0 < x ^ s - r ∧ 0 < y ^ s - r) ∨ r < 0) :
    r * (a * _root_.HlawkaSchatten.signedPower (1 / s) (x ^ s - u * r) +
        b * _root_.HlawkaSchatten.signedPower (1 / s) (y ^ s - u * r)) ≤
      r * (_root_.HlawkaSchatten.signedPower (1 / s) (1 - u * r) + (a * x + b * y) - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hrp : 0 < 1 / s := one_div_pos.mpr hs0
  let C := a * x + b * y
  have hC0 : 0 < C := add_pos (mul_pos ha hx) (mul_pos hb hy)
  rcases hcase with hD | hT | hneg
  · have hv0 : 0 ≤ u * r := mul_nonneg hu0 hD.1.le
    have hv1 : u * r ≤ 1 :=
      (mul_le_mul_of_nonneg_right hu1 hD.1.le).trans (by linarith [hD.2.1])
    have h1 := inversePower_shift_le hs hx.le hD.2.2.1 hv0 hv1
    have h2 := inversePower_shift_le hs hy.le hD.2.2.2 hv0 hv1
    apply mul_le_mul_of_nonneg_left _ hD.1.le
    rw [signedPower_nonneg hrp (sub_nonneg.mpr hv1)]
    have h := add_le_add (mul_le_mul_of_nonneg_left h1 ha.le)
      (mul_le_mul_of_nonneg_left h2 hb.le)
    calc
      _ ≤ a * ((1 - u * r) ^ (1 / s) + x - 1) +
          b * ((1 - u * r) ^ (1 / s) + y - 1) := h
      _ = (a + b) * ((1 - u * r) ^ (1 / s) - 1) + a * x + b * y := by ring
      _ = _ := by rw [hab]; ring
  · have hv0 : 0 ≤ u * r := mul_nonneg hu0 hT.1
    have hvr : u * r ≤ r := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hu1 hT.1
    have hv1 : u * r ≤ 1 := hvr.trans hT.2.1
    have hxs : 0 ≤ x ^ s - u * r := by linarith [hT.2.2.1]
    have hys : 0 ≤ y ^ s - u * r := by linarith [hT.2.2.2]
    let d := (u * r) ^ (1 / s)
    let zx := (x ^ s - u * r) ^ (1 / s)
    let zy := (y ^ s - u * r) ^ (1 / s)
    have hd : 0 ≤ d := Real.rpow_nonneg hv0 _
    have hzx : 0 ≤ zx := Real.rpow_nonneg hxs _
    have hzy : 0 ≤ zy := Real.rpow_nonneg hys _
    have hdp : d ^ s = u * r := root_power hs0 hv0
    have hzxp : zx ^ s = x ^ s - u * r := root_power hs0 hxs
    have hzyp : zy ^ s = y ^ s - u * r := root_power hs0 hys
    have hnx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![zx, d] : Fin 2 → ℝ) = x :=
      norm_two_eq hs0 hzx hd hx.le (by rw [hzxp, hdp]; ring)
    have hny : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![zy, d] : Fin 2 → ℝ) = y :=
      norm_two_eq hs0 hzy hd hy.le (by rw [hzyp, hdp]; ring)
    have hmean := norm_two_mean (x := zx) (y := zy) (c := d) hs ha hb hab
    rw [hnx, hny] at hmean
    have hm0 : 0 ≤ a * zx + b * zy := add_nonneg (mul_nonneg ha.le hzx) (mul_nonneg hb.le hzy)
    have hmp := Real.rpow_le_rpow (lpNorm_nonneg s (![a * zx + b * zy, d] : Fin 2 → ℝ))
      hmean hs0.le
    rw [lpNorm_rpow hs0] at hmp
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_of_nonneg hm0, abs_of_nonneg hd, hdp] at hmp
    have hCs : 0 ≤ C ^ s - u * r := by
      have hz := Real.rpow_nonneg hm0 s
      change (a * zx + b * zy) ^ s + u * r ≤ C ^ s at hmp
      linarith
    have hroot : a * zx + b * zy ≤ (C ^ s - u * r) ^ (1 / s) := by
      apply (Real.rpow_le_rpow_iff hm0 (Real.rpow_nonneg hCs _) hs0).mp
      rw [root_power hs0 hCs]
      change (a * zx + b * zy) ^ s + u * r ≤ C ^ s at hmp
      linarith
    have hshift := inversePower_shift_le hs hC0.le hC hv0 hv1
    rw [signedPower_nonneg hrp hCs] at hshift
    rw [signedPower_nonneg hrp hxs, signedPower_nonneg hrp hys,
      signedPower_nonneg hrp (sub_nonneg.mpr hv1)]
    apply mul_le_mul_of_nonneg_left _ hT.1
    change a * zx + b * zy ≤ (1 - u * r) ^ (1 / s) + C - 1
    exact hroot.trans hshift
  · have hv0 : 0 ≤ -(u * r) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu0 hneg.le)
    let d := (-(u * r)) ^ (1 / s)
    have hd : 0 ≤ d := Real.rpow_nonneg hv0 _
    have hdp : d ^ s = -(u * r) := root_power hs0 hv0
    have hxs : 0 ≤ x ^ s - u * r := by linarith [Real.rpow_nonneg hx.le s]
    have hys : 0 ≤ y ^ s - u * r := by linarith [Real.rpow_nonneg hy.le s]
    have h1s : 0 ≤ 1 - u * r := by linarith
    have hnx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![x, d] : Fin 2 → ℝ) = (x ^ s - u * r) ^ (1 / s) :=
      norm_two_eq hs0 hx.le hd (Real.rpow_nonneg hxs _)
        (by rw [hdp, root_power hs0 hxs]; ring)
    have hny : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![y, d] : Fin 2 → ℝ) = (y ^ s - u * r) ^ (1 / s) :=
      norm_two_eq hs0 hy.le hd (Real.rpow_nonneg hys _)
        (by rw [hdp, root_power hs0 hys]; ring)
    have hn1 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![1, d] : Fin 2 → ℝ) = (1 - u * r) ^ (1 / s) :=
      norm_two_eq hs0 zero_le_one hd (Real.rpow_nonneg h1s _)
        (by rw [hdp, root_power hs0 h1s, Real.one_rpow]; ring)
    have hmean := norm_two_mean (x := x) (y := y) (c := d) hs ha hb hab
    rw [hnx, hny] at hmean
    have hinc := norm_two_increment hs hC hd
    rw [hn1] at hinc
    rw [signedPower_nonneg hrp hxs, signedPower_nonneg hrp hys, signedPower_nonneg hrp h1s]
    apply mul_le_mul_of_nonpos_left _ hneg.le
    change (1 - u * r) ^ (1 / s) + C - 1 ≤
      a * (x ^ s - u * r) ^ (1 / s) + b * (y ^ s - u * r) ^ (1 / s)
    linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
