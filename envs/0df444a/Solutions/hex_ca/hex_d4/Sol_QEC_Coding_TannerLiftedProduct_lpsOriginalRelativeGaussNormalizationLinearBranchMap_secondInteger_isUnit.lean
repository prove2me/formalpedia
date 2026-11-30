-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationLinearBranchMap_secondInteger_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T11:05:03.713372+00:00
-- url     : https://prove2.me/submissions/13f58b95-70d9-479f-a8b1-789fb61d45c0

import Definitions.hex_06.hex_bd.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusDescent
import Definitions.hex_ed.hex_6d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondUnits
import Theorems.hex_f4.hex_f1.Thm_P2M_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerPolynomial_eval__hom_5c9005d9bf86
import Theorems.hex_8b.hex_52.Thm_P2M_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerPolynomial_eval__frobenius_e48cc4f8f4fd
import Theorems.hex_bb.hex_14.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussMaximalResidue_integerPolynomial_isUnit
import Theorems.hex_3b.hex_22.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussMaximalResidue_charP
import Theorems.hex_c2.hex_34.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationLinearBranchMap_secondJ


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (q : Ideal (LPSOriginalGaussAffineOrder N hN p)) [q.IsMaximal]
    (P : Polynomial ℤ) (hP : P ∉ lpsOriginalGaussPrime p) :
    IsUnit (lpsOriginalRelativeGaussNormalizationLinearBranchMap N p hNp h4N hN hpN q
      (P.eval₂ (Int.castRingHom (LPSOriginalRelativeGaussNormalization N p hNp h4N hN))
        (lpsOriginalRelativeGaussNormalizationSecondJ N p hNp h4N hN))) := by
  let K := LPSOriginalGaussAffineOrder N hN p ⧸ q
  let : Field K := Ideal.Quotient.field q
  let : CharP K p := lpsOriginalGaussMaximalResidue_charP N hN p q
  rw [lpsOriginalIntegerPolynomial_eval₂_hom,
    lpsOriginalRelativeGaussNormalizationLinearBranchMap_secondJ,
    ← lpsOriginalIntegerPolynomial_eval₂_frobenius]
  exact (lpsOriginalGaussMaximalResidue_integerPolynomial_isUnit N hN p q P hP).pow p
end QEC.Coding.TannerLiftedProduct
