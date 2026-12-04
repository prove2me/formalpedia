-- Prove2me | Theorems.hex_41.hex_d5.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_one_iff
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.le_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:18.663075+00:00
-- url     : https://prove2.me/theorems/41d59533-f5ca-5a25-a15a-c423bed44326
-- title:
--   Loc B: le one iff
-- statement:
--   The Loc B construction uses the le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L39-L40

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}

theorem PositivityTheory.ThKEnd.Cusp.LocB.le_one_iff (h : IsUnif ϖ) {x : k} : Le ϖ 1 x ↔ valuation k x < 1 := by sorry
