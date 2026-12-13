-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalJumpKernelTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:21.531515+00:00
-- url     : https://prove2.me/submissions/c05796dc-ffd6-43c3-bc8b-d12319dd4fb9

import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product

open MeasureTheory Set AvramDividend.Classical
noncomputable section

theorem solution (J W F : ℝ → ℝ) (θ A B : ℝ)
    (hA : A ≠ 0)
    (hJ : IntegrableOn (fun s => Real.exp (-(θ*s))*J s) (Ioi 0))
    (hW : IntegrableOn (fun s => Real.exp (-(θ*s))*W s) (Ioi 0))
    (hF : IntegrableOn (fun s => Real.exp (-(θ*s))*F s) (Ioi 0))
    (hLW : (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*W s) = A⁻¹)
    (hC : ∀ x : ℝ, 0 ≤ x → (∫ s in Ioc (0 : ℝ) x, J s*W (x-s)) = B*W x-F x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*J s) =
      B - A*(∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*F s) := by
  let e (s : ℝ) := Real.exp (-(θ*s))
  have hP := positive_causal_convolution_laplace_product J W θ hJ hW
  have hEq : (∫ z in Ioi (0 : ℝ), e z*(∫ s in Ioc (0 : ℝ) z,J s*W (z-s))) =
      ∫ z in Ioi (0 : ℝ), B*(e z*W z) - e z*F z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change e z*(∫ s in Ioc (0 : ℝ) z,J s*W (z-s)) = _
    rw [hC z hz.le]
    ring
  change (∫ z in Ioi (0 : ℝ), e z*(∫ s in Ioc (0 : ℝ) z,J s*W (z-s))) = _ at hP
  rw [hEq] at hP
  have hSub : (∫ z in Ioi (0 : ℝ), B*(e z*W z)-e z*F z) =
      (∫ z in Ioi (0 : ℝ), B*(e z*W z)) - (∫ z in Ioi (0 : ℝ), e z*F z) :=
    integral_sub (hW.const_mul B) hF
  rw [hSub,integral_const_mul] at hP
  change (∫ z in Ioi (0 : ℝ), e z*W z) = A⁻¹ at hLW
  change B*(∫ z in Ioi (0 : ℝ), e z*W z) - (∫ z in Ioi (0 : ℝ), e z*F z) =
    (∫ z in Ioi (0 : ℝ), e z*J z)*(∫ z in Ioi (0 : ℝ), e z*W z) at hP
  rw [hLW] at hP
  apply (mul_right_cancel₀ (inv_ne_zero hA))
  rw [← hP]
  field_simp
  <;> ring
