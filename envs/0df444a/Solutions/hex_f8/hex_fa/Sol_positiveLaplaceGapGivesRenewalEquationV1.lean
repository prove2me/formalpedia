-- Prove2me | solution 1 for positiveLaplaceGapGivesRenewalEquationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:14:45.395057+00:00
-- url     : https://prove2.me/submissions/3e97845b-310b-42ba-bfd2-7f61a3fc2427

import Mathlib
import Theorems.hex_73.hex_b4.Thm_Kyprianou_Ch05_renewalLaplaceGeometric
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_5a.hex_a4.Thm_AvramDividend_Classical_positive_laplace_functional_convolution
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (hGap : ∀ θ : ℝ, 0 < θ →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1) :
    renewalMeasure A = Measure.dirac (0 : ℝ) + (renewalMeasure A).conv A := by
  apply measureEqOfFinitePositiveLaplace
  · intro θ hθ
    rw [renewalLaplaceGeometric]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (hGap θ hθ)).ne')
  · intro θ hθ
    let p := ∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂A
    have hp : p < 1 := hGap θ hθ
    rw [lintegral_add_measure,lintegral_dirac,AvramDividend.Classical.positive_laplace_functional_convolution,
      renewalLaplaceGeometric]
    simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one]
    change (1-p)⁻¹ = 1+(1-p)⁻¹*p
    have hn : (1-p) ≠ 0 := (tsub_pos_of_lt hp).ne'
    have hf : (1-p) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    calc
      _ = ((1-p)+p)*(1-p)⁻¹ := by rw [tsub_add_cancel_of_le hp.le,one_mul]
      _ = _ := by rw [add_mul,ENNReal.mul_inv_cancel hn hf,mul_comm p _]
