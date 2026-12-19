-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.positiveColumnResponse_le_support
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:07.997343+00:00
-- url     : https://prove2.me/submissions/b9d9d10a-7e2f-4410-b7ef-a6cf4b0d4b86

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
import Definitions.hex_88.hex_b6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponseSupport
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem power_ball_mix {u a b w : ℝ} (hu : 0 < u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : a ^ u + b ^ u = 1) :
    (a * (1 - w)) ^ (u / (u + 1)) + (b * w) ^ (u / (u + 1)) ≤ 1 := by
  let r := u + 1
  let q := u / (u + 1)
  let r' := (u + 1) / u
  have hr1 : 1 < r := by dsimp only [r]; linarith only [hu]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hq0 : 0 < q := div_pos hu hr0
  have hwm : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hconj : r.HolderConjugate r' := by
    simpa only [Real.conjExponent, r, r', add_sub_cancel_right] using
      (Real.HolderConjugate.conjExponent hr1)
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![a ^ q, b ^ q] : Fin 2 → ℝ)
    (![(1 - w) ^ q, w ^ q] : Fin 2 → ℝ) hconj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ha q), abs_of_nonneg (Real.rpow_nonneg hb q),
    abs_of_nonneg (Real.rpow_nonneg hwm q), abs_of_nonneg (Real.rpow_nonneg hw.1 q)] at hh
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb,
    ← Real.rpow_mul hwm, ← Real.rpow_mul hw.1] at hh
  have hqr : q * r = u := by dsimp only [q, r]; field_simp [hr0.ne']
  have hqr' : q * r' = 1 := by dsimp only [q, r']; field_simp [hr0.ne', hu.ne']
  rw [hqr, hqr', Real.rpow_one, Real.rpow_one, hbudget,
    show 1 - w + w = (1 : ℝ) by ring, Real.one_rpow, Real.one_rpow, one_mul] at hh
  rw [Real.mul_rpow ha hwm, Real.mul_rpow hb hw.1]
  exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The full scalar support bound, including x=1, H=0 and t=x=0. -/
theorem _root_.solution {u x H t : ℝ} (hu : 1 < u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hH : H ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse u x t - H * t ≤ positiveColumnSupport u x H := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hur : 0 < u + 1 := by linarith only [hu0]
  have ht : 0 ≤ t := hx.1.trans hxt
  let a := 1 - x ^ u
  let D := (a + t ^ u) ^ (1 / u)
  let y := t / D
  let z := a ^ (1 / u) / D
  let w := H * D
  let q := u / (u + 1)
  let G0 := (H ^ u * a) ^ (1 / (u + 1))
  have hxp : x ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu0.le
  have ha : 0 ≤ a := by dsimp only [a]; linarith only [hxp]
  have ha1 : a ≤ 1 := by dsimp only [a]; exact sub_le_self _ (Real.rpow_nonneg hx.1 u)
  have hbase : 1 ≤ a + t ^ u := by
    have hh := Real.rpow_le_rpow hx.1 hxt hu0.le
    dsimp only [a]
    linarith only [hh]
  have hbase0 : 0 < a + t ^ u := zero_lt_one.trans_le hbase
  have hD : 0 < D := Real.rpow_pos_of_pos hbase0 _
  have hy : 0 ≤ y := div_nonneg ht hD.le
  have hz : 0 ≤ z := div_nonneg (Real.rpow_nonneg ha _) hD.le
  have hw : 0 ≤ w := mul_nonneg hH.1 hD.le
  have hq : 0 < q := div_pos hu0 hur
  have hDp : D ^ u = a + t ^ u := by
    dsimp only [D]
    rw [← Real.rpow_mul hbase0.le, one_div_mul_cancel hu0.ne', Real.rpow_one]
  have hap : (a ^ (1 / u)) ^ u = a := by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hu0.ne', Real.rpow_one]
  have hbudget : y ^ u + z ^ u = 1 := by
    dsimp only [y, z]
    rw [Real.div_rpow ht hD.le, Real.div_rpow (Real.rpow_nonneg ha _) hD.le, hap, hDp]
    field_simp [hbase0.ne']
    <;> ring
  have hprod0 : 0 ≤ H ^ u * a := mul_nonneg (Real.rpow_nonneg hH.1 u) ha
  have hprod1 : H ^ u * a ≤ 1 := by
    have hpow : H ^ u ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hH.1 hH.2 hu0.le
    have hh := mul_le_mul_of_nonneg_right hpow ha
    nlinarith only [hh, ha1]
  have hG01 : G0 ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hprod0 hprod1 (one_div_pos.mpr hur).le
  have hGnonneg : 0 ≤ positiveColumnSupport u x H :=
    Real.rpow_nonneg (by change 0 ≤ 1 - G0; linarith only [hG01]) _
  have hresp : positiveColumnResponse u x t = y := by
    unfold positiveColumnResponse
    dsimp only [y, D, a]
    congr 1 <;> congr 1 <;> ring
  have hcost : positiveColumnResponse u x t - H * t = y * (1 - w) := by
    rw [hresp]
    dsimp only [y, w]
    field_simp [hD.ne']
    <;> ring
  rw [hcost]
  by_cases hw1 : 1 ≤ w
  · exact (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr hw1)).trans hGnonneg
  · have hwm : 0 ≤ 1 - w := sub_nonneg.mpr (le_of_not_ge hw1)
    have hmix := power_ball_mix hu0 hy hz ⟨hw, (le_of_not_ge hw1)⟩ hbudget
    have hzw : z * w = H * a ^ (1 / u) := by
      dsimp only [z, w]
      field_simp [hD.ne']
      <;> ring
    have hG0 : (z * w) ^ q = G0 := by
      rw [hzw]
      dsimp only [G0]
      rw [Real.mul_rpow hH.1 (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
        Real.mul_rpow (Real.rpow_nonneg hH.1 u) ha, ← Real.rpow_mul hH.1]
      have he1 : (1 / u) * q = 1 / (u + 1) := by dsimp only [q]; field_simp [hu0.ne', hur.ne']
      have he2 : u * (1 / (u + 1)) = q := by dsimp only [q]; ring
      rw [he1, he2]
    change (y * (1 - w)) ^ q + (z * w) ^ q ≤ 1 at hmix
    rw [hG0] at hmix
    have hpow : (y * (1 - w)) ^ q ≤ 1 - G0 := by linarith only [hmix]
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hy hwm) q)
      hpow (one_div_pos.mpr hq).le
    rw [← Real.rpow_mul (mul_nonneg hy hwm), mul_one_div_cancel hq.ne', Real.rpow_one] at hh
    have he : 1 / q = 1 + 1 / u := by dsimp only [q]; field_simp [hu0.ne', hur.ne']
    rw [he] at hh
    exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
