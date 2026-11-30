-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateTiltMarginalEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:42:32.72969+00:00
-- url     : https://prove2.me/submissions/01ad4b80-910e-4c2b-82cb-c19a7887ea07

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_bc.hex_2b.Thm_Kyprianou_Ch05_bivariateTiltLaplaceV1
open Kyprianou.Ch05
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (mu nu : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hLap : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂nu)
    (a : ℝ) (ha : 0 < a) :
    (mu.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd =
    (nu.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd := by
  apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
  · intro b hb
    rw [bivariateTiltLaplaceV1]
    have hle : (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) ≤ ∫⁻ _z, (1 : ENNReal) ∂mu := by
      apply lintegral_mono_ae
      filter_upwards [hmu] with z hz
      apply ENNReal.ofReal_le_iff_le_toReal (by simp) |>.2
      simp only [ENNReal.toReal_one,Real.exp_le_one_iff]
      nlinarith [mul_nonneg ha.le hz.1,mul_nonneg hb.le hz.2]
    exact hle.trans_lt (by simp [measure_lt_top])
  · intro b hb
    rw [bivariateTiltLaplaceV1,bivariateTiltLaplaceV1]
    exact hLap a b ha hb

