-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:22:33.995635+00:00
-- url     : https://prove2.me/submissions/a6b4736e-7300-4fb3-96ea-65c81bb0da9a

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_08.hex_d6.Thm_Kyprianou_Ch10_LampertiRepair_equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane
import Theorems.hex_f1.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_one_vertical_line_of_exponential_transform_determines_real_measure
open MeasureTheory
set_option autoImplicit false
theorem solution (μ ν : Measure ℝ)
    (hμ : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) μ)
    (hν : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) ν)
    (heq : ∀ q > (0:ℝ), (∫ x, Real.exp (-q*x) ∂μ) = ∫ x, Real.exp (-q*x) ∂ν) :
    μ = ν := by
  have negI (ρ : Measure ℝ)
      (hρ : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) ρ) (t : ℝ) (ht : t < 0) :
      Integrable (fun x : ℝ => Real.exp (t*x)) ρ := by
    simpa only [neg_neg] using hρ (-t) (neg_pos.mpr ht)
  have he (t : ℝ) (ht : t < 0) :
      (∫ x, Real.exp (t*x) ∂μ) = ∫ x, Real.exp (t*x) ∂ν := by
    simpa only [neg_neg] using heq (-t) (neg_pos.mpr ht)
  have hcx := Kyprianou.Ch10.LampertiRepair.equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane μ ν (negI μ hμ) (negI ν hν) he
  exact Kyprianou.Ch10.LampertiRepair.one_vertical_line_of_exponential_transform_determines_real_measure μ ν (-1)
      (negI μ hμ (-1) (by norm_num)) (negI ν hν (-1) (by norm_num)) (fun s => by
        apply hcx
        simp)
