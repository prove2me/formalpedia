-- Prove2me | Theorems.hex_2b.hex_01.Thm_PositivityTheory_ThKCT_iwaEx_of
-- name    : PositivityTheory.ThKCT.iwaEx_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:29:05.894577+00:00
-- url     : https://prove2.me/theorems/2b01c40c-2fd3-5378-847b-7550f3b6c0f5
-- title:
--   Th KCT: iwa Ex of
-- statement:
--   The Th KCT construction uses the iwa Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/IwaExOf.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/IwaExOf.lean#L10-L14

import Definitions.hex_5e.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaGlob
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Definitions.hex_06.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaExOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem PositivityTheory.ThKCT.iwaEx_of (hS : StabEx) : IwaEx := by sorry
