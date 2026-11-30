-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalAffineKSeries_coeff_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:48:32.248909+00:00
-- url     : https://prove2.me/submissions/caf4a8d6-3f69-4050-ba67-a3693785085e

import Definitions.hex_24.hex_e1.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactFunctionFieldDegree
import Definitions.hex_2c.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactStabilizer
import Definitions.hex_48.hex_a7.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerQExpansion
import Definitions.hex_5a.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalModularEquation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Theorems.hex_f4.hex_1f.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalTaylorSeries_comp_const_mul
import Theorems.hex_ab.hex_2b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPhaseKSeries_coeff_integral
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_db.hex_51.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJQCoefficient_analytic_zero
import Theorems.hex_ef.hex_92.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJZSeries_mapC
import Theorems.hex_fc.hex_8e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalTaylorSeries_comp_pow
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (r : ℚ) (m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    IsIntegral ℤ ((lpsOriginalTaylorSeries
      (fun q : ℂ => lpsOriginalJQCoefficient
        (Function.Periodic.qParam 1 (r : ℂ)*q^m))).coeff n) := by
  have hf : AnalyticAt ℂ (fun q : ℂ => lpsOriginalJQCoefficient
      (Function.Periodic.qParam 1 (r : ℂ)*q)) 0 :=
    lpsOriginalJQCoefficient_analytic_zero.fun_comp_of_eq (by fun_prop) (by simp)
  rw [lpsOriginalTaylorSeries_comp_pow hf m hm,
    lpsOriginalTaylorSeries_comp_const_mul lpsOriginalJQCoefficient_analytic_zero,
    ← lpsOriginalJZSeries_mapC]
  by_cases hn : m ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul]
    exact lpsOriginalPhaseKSeries_coeff_integral r k
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hn]
    exact isIntegral_zero
end QEC.Coding.TannerLiftedProduct
