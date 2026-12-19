-- Prove2me | Theorems.hex_47.hex_af.Thm_GlobalTheory_T_conj_mean_kernel_pairing
-- name    : GlobalTheory.T.conj_mean_kernel_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:01:54.534219+00:00
-- url     : https://prove2.me/theorems/47afaedf-8725-5460-9af3-78b1f9d9cc12
-- title:
--   T: conj mean kernel pairing
-- statement:
--   The T construction uses the conj mean kernel pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KernelConjMeanPairingStandardKType.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KernelConjMeanPairingStandardKType.lean#L55-L56

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_c9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandard
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_6e.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ConjTopAtOfRankLeOfWeightLe
import Definitions.hex_1f.hex_65.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ConjugateRowBoundOfDictionary
import Definitions.hex_96.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandardStatement
import Definitions.hex_94.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KernelConjMeanPairingStandardKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.SumSize.OppConj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_mean_kernel_pairing : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → PairStdK := by sorry
