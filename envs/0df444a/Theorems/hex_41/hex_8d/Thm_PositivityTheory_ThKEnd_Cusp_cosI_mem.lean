-- Prove2me | Theorems.hex_41.hex_8d.Thm_PositivityTheory_ThKEnd_Cusp_cosI_mem
-- name    : PositivityTheory.ThKEnd.Cusp.cosI_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:15.997971+00:00
-- url     : https://prove2.me/theorems/418dce93-8cfa-5f78-85db-141b4e3a65a1
-- title:
--   Cusp: cos I mem
-- statement:
--   The Cusp construction uses the cos I mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L23-L30

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem PositivityTheory.ThKEnd.Cusp.cosI_mem {L : AddSubgroup V} (ho : IsOpen (L : Set V)) (hc : IsCompact (L : Set V)) (x : V) : cosI L x ∈ SB V := by sorry
