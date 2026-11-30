-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.jacobiWeightedTriangularSeries_eq_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:09:17.509889+00:00
-- url     : https://prove2.me/submissions/881dcb46-f35f-4784-842e-17fb51db2134

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
import Theorems.hex_82.hex_90.Thm_QEC_Coding_TannerLiftedProduct_mem_integerTriangularRoots_iff
import Theorems.hex_ba.hex_2a.Thm_QEC_Coding_TannerLiftedProduct_integerTriangularRoots_zero
import Theorems.hex_36.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalBilateralTriangularSeries
import Theorems.hex_b4.hex_67.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalBilateralTriangularSeries
import Theorems.hex_85.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalTriangularThetaSeries
import Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
import Theorems.hex_b1.hex_60.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedTriangularSeries
import Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
import Theorems.hex_66.hex_93.Thm_QEC_Coding_TannerLiftedProduct_coeff_X_mul_derivative
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_99.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSquareProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_b2.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiTriangularProduct
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiTriangularProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


attribute [local simp] QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    jacobiWeightedTriangularSeries =
      rationalBilateralTriangularSeries +
        PowerSeries.C 4 *
          (PowerSeries.X *
            PowerSeries.derivative ℚ rationalBilateralTriangularSeries) := by
  ext n
  rw [coeff_jacobiWeightedTriangularSeries, map_add,
    PowerSeries.coeff_C_mul, coeff_X_mul_derivative,
    coeff_rationalBilateralTriangularSeries]
  calc
    ∑ z ∈ integerTriangularRoots n, (2 * (z : ℚ) + 1) ^ 2 =
        ∑ _z ∈ integerTriangularRoots n, (1 + 4 * n : ℚ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := (mem_integerTriangularRoots_iff n z).mp hz
      have hzq : (z : ℚ) ^ 2 + z = n := by exact_mod_cast hz'
      nlinarith
    _ = (integerTriangularRoots n).card +
        4 * ((n : ℚ) * (integerTriangularRoots n).card) := by
      simp
      ring
end QEC.Coding.TannerLiftedProduct
