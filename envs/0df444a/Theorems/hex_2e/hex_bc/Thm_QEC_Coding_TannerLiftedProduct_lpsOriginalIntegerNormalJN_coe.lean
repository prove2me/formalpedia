-- Prove2me | Theorems.hex_2e.hex_bc.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalJN_coe
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalJN_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T08:56:16.287175+00:00
-- url     : https://prove2.me/theorems/2ebc73dd-41e7-4934-b015-e16f7f1c1d9b
-- title:
--   Tanner Lifted Product: lps Original Integer Normal JN coe
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Normal JN coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalPrimeIntegralHeckeRelation.lean#L131-L136
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalPrimeIntegralHeckeRelation.lean#L131-L136

import Definitions.hex_27.hex_ac.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalHeckePullback
import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_29.hex_a1.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeKronecker
import Definitions.hex_74.hex_75.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralFricke
import Definitions.hex_5f.hex_86.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerLevelMorphism
import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalJN_coe (N : ℕ) [NeZero N] (hN : 0 < N) :
    letI := lpsOriginalJFractionEmbeddingQ.toAlgebra
    letI := (lpsOriginalIntegerBaseToGeneratedField N hN).toAlgebra
    (lpsOriginalIntegerNormalJN N hN).val.val =
      lpsOriginalJNInFractionField N hN := by sorry
