-- Prove2me | Theorems.hex_05.hex_25.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationPrimeOver_classification
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationPrimeOver_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:33:07.23075+00:00
-- url     : https://prove2.me/theorems/05259c65-8313-47c6-97df-e0165f2d3ad5
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization Prime Over classification
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization Prime Over classification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L397-L417
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L397-L417

import Definitions.hex_1a.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussBranches
import Definitions.hex_05.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalizationBranches
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationPrimeOver_classification
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (q : Ideal (LPSOriginalGaussAffineOrder N hN p)) [q.IsMaximal]
    (P : Ideal (LPSOriginalRelativeGaussNormalization N p hNp h4N hN)) [P.IsPrime]
    (hPq : P.comap (lpsOriginalRelativeGaussNormalizationCoefficients N p hNp h4N hN hpN) = q) :
    P = LPSOriginalRelativeGaussNormalizationLinearBranchIdeal N p hNp h4N hN hpN q ∨
      P = LPSOriginalRelativeGaussNormalizationInseparableBranchIdeal N p hNp h4N hN hpN q := by sorry
