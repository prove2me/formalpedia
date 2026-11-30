-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsHeckeIntersection_conjugate_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:07:02.78164+00:00
-- url     : https://prove2.me/submissions/2cf28b31-127f-45be-832b-e392b88b963b

import Definitions.hex_29.hex_26.Def_QEC_Coding_ExpanderCodes_LPSHeckeRepresentatives
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Definitions.hex_40.hex_dd.Def_QEC_Coding_ExpanderCodes_LPSHeckeIntersections
import Theorems.hex_3c.hex_a7.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckeIntersection_conjugateMatrix
import Theorems.hex_5e.hex_e4.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckeConjugateIntersection_mem
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_3b.hex_ac.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckeRightFactorGL
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex
open scoped MatrixGroups UpperHalfPlane ModularForm
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N p : ℕ) [Fact p.Prime]
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (N*p)) :
    ∃δ : SL(2,ℤ),δ ∈ lpsHeckeConjugateIntersection N p ∧
      lpsHeckeUpperGL ℝ p none * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ δ * lpsHeckeUpperGL ℝ p none := by
  obtain ⟨δ,hδ,he⟩ := lpsHeckeIntersection_conjugateMatrix N p γ hγ
  refine ⟨δ,(lpsHeckeConjugateIntersection_mem N p δ).mpr ⟨hδ,?_⟩,
    lpsHeckeRightFactorGL ℝ p none none γ δ he⟩
  have hb := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) he
  refine ⟨γ 0 1,?_⟩
  simpa [lpsHeckeUpperMatrix,Matrix.mul_apply,Fin.sum_univ_two] using hb.symm
end QEC.Coding.TannerLiftedProduct
