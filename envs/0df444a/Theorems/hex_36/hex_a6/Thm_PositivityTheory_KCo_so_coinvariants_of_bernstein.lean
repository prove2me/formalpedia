-- Prove2me | Theorems.hex_36.hex_a6.Thm_PositivityTheory_KCo_so_coinvariants_of_bernstein
-- name    : PositivityTheory.KCo.so_coinvariants_of_bernstein
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:01.568032+00:00
-- url     : https://prove2.me/theorems/36a67205-b47c-5e37-aeb6-af4373b5cbd8
-- title:
--   KCo: so coinvariants of bernstein
-- statement:
--   The KCo construction uses the so coinvariants of bernstein property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/SoCoinvariantsOfBernstein.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/SoCoinvariantsOfBernstein.lean#L7-L8

import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KCo

theorem PositivityTheory.KCo.so_coinvariants_of_bernstein (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hK : GlobalTheory.ThK.KFin) : PositivityTheory.ThKF.SoCoinv := by sorry
