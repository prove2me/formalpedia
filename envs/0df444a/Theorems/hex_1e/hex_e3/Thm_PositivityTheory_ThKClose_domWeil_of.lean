-- Prove2me | Theorems.hex_1e.hex_e3.Thm_PositivityTheory_ThKClose_domWeil_of
-- name    : PositivityTheory.ThKClose.domWeil_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:53:42.660615+00:00
-- url     : https://prove2.me/theorems/1ee34dd7-02cb-54bb-b71b-e4c104b6df3c
-- title:
--   Th KClose: dom Weil of
-- statement:
--   The Th KClose construction uses the dom Weil of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/DomWeilOf.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/DomWeilOf.lean#L11-L11

import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f9.hex_d9.Def_Development_WeilBound_ThetaLifts_WeilDomination_DomWeilOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKClose

theorem PositivityTheory.ThKClose.domWeil_of (h : PositivityTheory.ThKEst.DomWeilU) : PositivityTheory.ThKEst.DomWeil := by sorry
