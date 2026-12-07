-- Prove2me | Theorems.hex_1b.hex_23.Thm_PositivityTheory_KCo_kCoinv_of_dict
-- name    : PositivityTheory.KCo.kCoinv_of_dict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:43.523555+00:00
-- url     : https://prove2.me/theorems/1b237327-adaa-5f07-8a7c-710edbc1919a
-- title:
--   KCo: k Coinv of dict
-- statement:
--   The KCo construction uses the k Coinv of dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KCoinvOfDict.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KCoinvOfDict.lean#L9-L10

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_67.hex_b1.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsExtZ
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_d5.hex_e7.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSplit
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KCo

theorem PositivityTheory.KCo.kCoinv_of_dict (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hD : DictSt) : GlobalTheory.ThK.KCoinv := by sorry
