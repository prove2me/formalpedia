-- Prove2me | Theorems.hex_3e.hex_d4.Thm_CrystallineSemistableComparison_Onto_ontoAll_of
-- name    : CrystallineSemistableComparison.Onto.ontoAll_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:59:05.660295+00:00
-- url     : https://prove2.me/theorems/3ed44492-cb1b-5232-9650-e39827b5a921
-- title:
--   Onto: onto All of
-- statement:
--   The Onto construction uses the onto All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/OntoAllOf.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/OntoAllOf.lean#L47-L48

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto

theorem CrystallineSemistableComparison.Onto.ontoAll_of (h : Parts) (hS : SqEx3) (hD : DiagEt3) (hF : EtFin) : OntoAll := by sorry
