-- Prove2me | Theorems.hex_30.hex_ac.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalization_secondInteger_isUnit
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalization_secondInteger_isUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:59:12.159676+00:00
-- url     : https://prove2.me/theorems/30ac5c6e-8e7e-4299-a4e9-c63272695f85
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization second Integer is Unit
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization second Integer is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondUnits.lean#L169-L202
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondUnits.lean#L169-L202

import Definitions.hex_06.hex_bd.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusDescent
import Definitions.hex_ed.hex_6d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondUnits
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalization_secondInteger_isUnit
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (P : Polynomial ℤ) (hP : P ∉ lpsOriginalGaussPrime p) :
    IsUnit (P.eval₂ (Int.castRingHom (LPSOriginalRelativeGaussNormalization N p hNp h4N hN))
      (lpsOriginalRelativeGaussNormalizationSecondJ N p hNp h4N hN)) := by sorry
