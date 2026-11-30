-- Prove2me | solution 1 for Kyprianou.Ch06.weightedSupremumTailKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:37:50.00873+00:00
-- url     : https://prove2.me/submissions/362f910b-303a-4fb1-a056-641fc78b198a

import Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch05_passageExponentialPrimitiveV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (beta q : ℝ)
    (hb : 0 ≤ beta) (hq : 0 < q) (hs : Q (Iio 0) = 0) :
    (∫ x in Ioi (0 : ℝ), Real.exp ((beta-q)*x) *
      (∫ z in Ioi x, Real.exp (-beta*z) ∂Q)) =
      if q = beta then ∫ z, z * Real.exp (-beta*z) ∂Q
      else ((∫ z, Real.exp (-beta*z) ∂Q) -
        (∫ z, Real.exp (-q*z) ∂Q)) / (q-beta) := by
  let v : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun p =>
    if p.1 < p.2 then Real.exp (-q*p.1) * Real.exp (-beta*(p.2-p.1)) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const
  have he : Integrable (fun x : ℝ => Real.exp (-q*x)) v :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0
  have hprod := he.mul_prod (integrable_const (1 : ℝ) (μ := Q))
  have hfi : Integrable f (v.prod Q) := by
    refine hprod.mono' hf.aestronglyMeasurable ?_
    filter_upwards [] with p
    dsimp [f]
    by_cases hp : p.1 < p.2
    · simp only [hp, if_true, mul_one]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr hp.le)))
    · simp [hp, Real.exp_nonneg]
  have hn : ∀ᵐ z ∂Q, 0 ≤ z := by
    rw [ae_iff]
    have he : {z : ℝ | ¬ 0 ≤ z} = Iio 0 := by ext z; simp [not_le]
    rw [he,hs]
  have hi (a : ℝ) (ha : 0 ≤ a) : Integrable (fun z : ℝ => Real.exp (-a*z)) Q := by
    apply Integrable.of_bound (C := 1) (by fun_prop)
    filter_upwards [hn] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hz)
  have hfactor (x z : ℝ) :
      Real.exp (-q*x) * Real.exp (-beta*(z-x)) =
        Real.exp ((beta-q)*x) * Real.exp (-beta*z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hx (x : ℝ) : (∫ z, f (x,z) ∂Q) =
      Real.exp ((beta-q)*x) * (∫ z in Ioi x, Real.exp (-beta*z) ∂Q) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : x < z
    · simpa [f,hz,Set.indicator_apply] using hfactor x z
    · simp [f,hz]
  have hz (z : ℝ) (hz : 0 ≤ z) :
      (∫ x, f (x,z) ∂v) =
        if q = beta then z * Real.exp (-beta*z)
        else (Real.exp (-beta*z) - Real.exp (-q*z)) / (q-beta) := by
    have h1 : (∫ x, f (x,z) ∂v) =
        Real.exp (-beta*z) * ∫ x in (0 : ℝ)..z, Real.exp ((beta-q)*x) := by
      rw [intervalIntegral.integral_of_le hz, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      have h2 : (∫ x, f (x,z) ∂v) =
          ∫ x, (Iio z).indicator (fun x => Real.exp (-beta*z) * Real.exp ((beta-q)*x)) x ∂v := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases h : x < z
        · simpa [f,h,Set.indicator_apply,mul_comm] using hfactor x z
        · simp [f,h]
      rw [h2, integral_indicator measurableSet_Iio]
      dsimp [v]
      rw [Measure.restrict_restrict measurableSet_Iio]
      rw [show Iio z ∩ Ioi (0 : ℝ) = Ioo 0 z by ext x; simp [and_comm]]
    rw [h1]
    split_ifs with h
    · subst q
      simp [intervalIntegral.integral_const, mul_comm]
    · rw [Kyprianou.Ch05.passageExponentialPrimitiveV1 q beta z h,
        ← mul_div_assoc, mul_sub,mul_one,← Real.exp_add]
      rw [show -beta*z + (beta-q)*z = -q*z by ring]
  calc
    _ = ∫ x, ∫ z, f (x,z) ∂Q ∂v := by simp_rw [hx]; rfl
    _ = ∫ z, ∫ x, f (x,z) ∂v ∂Q := integral_integral_swap hfi
    _ = ∫ z, if q = beta then z * Real.exp (-beta*z)
        else (Real.exp (-beta*z) - Real.exp (-q*z)) / (q-beta) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hn] with z h
      exact hz z h
    _ = _ := by
      split_ifs with h
      · simp
      · rw [integral_div, integral_sub (hi beta hb) (hi q hq.le)]
