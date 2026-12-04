-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.cosI_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:53.949425+00:00
-- url     : https://prove2.me/submissions/de73b079-c3c8-454e-9f0d-ca51c4c6bcd3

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
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {L : AddSubgroup V} {x y : V} (h : y - x ∉ L) : cosI L x y = 0 :=
  Set.indicator_of_notMem (show y ∉ {y | y - x ∈ L} from h) _
end PositivityTheory.ThKEnd.Cusp
