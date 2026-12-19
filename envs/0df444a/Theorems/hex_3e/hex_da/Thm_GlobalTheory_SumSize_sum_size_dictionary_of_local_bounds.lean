-- Prove2me | Theorems.hex_3e.hex_da.Thm_GlobalTheory_SumSize_sum_size_dictionary_of_local_bounds
-- name    : GlobalTheory.SumSize.sum_size_dictionary_of_local_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:14:10.429152+00:00
-- url     : https://prove2.me/theorems/3eda4f48-4114-5317-b4a6-a829ea5bd73b
-- title:
--   Sum Size: sum size dictionary of local bounds
-- statement:
--   The Sum Size construction uses the sum size dictionary of local bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/SumSizeDictionaryOfLocalBounds.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/SumSizeDictionaryOfLocalBounds.lean#L10-L15

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryBoundOfInputs
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_3e.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedDictionaryEventuallyLarge
import Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryBoundOfInputsStatement
import Definitions.hex_45.hex_87.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SumSizeDictionaryOfLocalBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.SumSize

theorem GlobalTheory.SumSize.sum_size_dictionary_of_local_bounds (hP : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hI : ∀ D, GlobalTheory.NormSum.Inp D) : DictK := by sorry
