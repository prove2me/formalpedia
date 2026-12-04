-- Prove2me | solution 1 for renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:14:59.894253+00:00
-- url     : https://prove2.me/submissions/3ac50f53-77e2-4ed7-8123-addd488f1141

import Mathlib
import Theorems.hex_73.hex_b4.Thm_Kyprianou_Ch05_renewalLaplaceGeometric
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_bb.hex_a0.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_withdensity_to_iterated_public
import Theorems.hex_16.hex_38.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_tonelli_swap_public
import Theorems.hex_42.hex_6b.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_inner_exp_lintegral_public
import Theorems.hex_4d.hex_e8.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_laplace_tsub_public
import Theorems.hex_5a.hex_a4.Thm_AvramDividend_Classical_positive_laplace_functional_convolution
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch08.StageB
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A] (hsupp : A (Iio 0) = 0)
    (hGap : ∀ θ : ℝ, 0 < θ →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1) :
    (renewalMeasure A).conv (volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)) =
      volume.restrict (Ici (0:ℝ)) := by
  let H : Measure ℝ := volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)
  let E (θ y : ℝ) := ENNReal.ofReal (Real.exp (-θ*y))
  have hH (θ : ℝ) (hθ : 0 < θ) :
      (∫⁻ y, E θ y ∂H) = (1 - ∫⁻ z, E θ z ∂A) / ENNReal.ofReal θ := by
    have h₁ := p2m81_tail_kernel_withdensity_to_iterated_public 1 A θ
    simp only [ENNReal.ofReal_one,one_mul] at h₁
    change (∫⁻ y, E θ y ∂H) = _ at h₁
    rw [h₁,p2m81_tail_kernel_tonelli_swap_public θ A inferInstance]
    simp_rw [p2m81_tail_kernel_inner_exp_lintegral_public θ hθ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hθ).ne'),p2m81_tail_kernel_laplace_tsub_public θ hθ A inferInstance hsupp]
  have hL (θ : ℝ) (hθ : 0 < θ) : (∫⁻ y, E θ y ∂volume.restrict (Ici (0:ℝ))) = (ENNReal.ofReal θ)⁻¹ := by
    rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici).symm]
    simpa [E,ENNReal.ofReal_div_of_pos hθ,ENNReal.ofReal_inv_of_pos hθ,div_eq_mul_inv] using
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi θ 0 hθ
  have hConv (θ : ℝ) (hθ : 0 < θ) :
      (∫⁻ y, E θ y ∂((renewalMeasure A).conv H)) = (ENNReal.ofReal θ)⁻¹ := by
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-θ*z)) ∂((renewalMeasure A).conv H)) = _
    rw [AvramDividend.Classical.positive_laplace_functional_convolution,renewalLaplaceGeometric]
    change _ * (∫⁻ y, E θ y ∂H) = _
    rw [hH θ hθ,div_eq_mul_inv,← mul_assoc]
    have hn : (1 - ∫⁻ y, E θ y ∂A) ≠ 0 := (tsub_pos_of_lt (hGap θ hθ)).ne'
    have hf : (1 - ∫⁻ y, E θ y ∂A) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    rw [ENNReal.inv_mul_cancel hn hf,one_mul]
  change (renewalMeasure A).conv H = _
  apply measureEqOfFinitePositiveLaplace
  · intro θ hθ
    rw [show (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂((renewalMeasure A).conv H)) = _ from hConv θ hθ]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hθ).ne')
  · intro θ hθ
    exact (hConv θ hθ).trans (hL θ hθ).symm
