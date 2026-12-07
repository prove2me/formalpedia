-- Prove2me | Theorems.hex_1d.hex_bb.Thm_PositivityTheory_KCo_dictX_proof_k
-- name    : PositivityTheory.KCo.dictX_proof_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:03.914808+00:00
-- url     : https://prove2.me/theorems/1dbb51e2-0d4d-51b1-81eb-d1332349e1fb
-- title:
--   KCo: dict X proof k
-- statement:
--   The KCo construction uses the dict X proof k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ItemsKcoinvPfDict.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ItemsKcoinvPfDict.lean#L10-L10

import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_71.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_DictXOfK
import Definitions.hex_0e.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ItemsKcoinvPfDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.KCo

theorem PositivityTheory.KCo.dictX_proof_k : _root_.PositivityTheory.KCo.DictX_k := by sorry
