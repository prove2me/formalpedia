-- Prove2me | Theorems.hex_1f.hex_c5.Thm_PositivityTheory_ThKEnd_Cusp_colL_colL
-- name    : PositivityTheory.ThKEnd.Cusp.colL_colL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:32.589071+00:00
-- url     : https://prove2.me/theorems/1fc5aebc-1f8f-55d2-b010-26cb44d282e0
-- title:
--   Cusp: col L col L
-- statement:
--   The Cusp construction uses the col L col L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L65-L66

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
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
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.ThKEnd.Cusp.colL_colL {i j : Fin d} {ρ ρ' : Fin d → k} (h : ρ' i = 0) (Y : Matrix (Fin n) (Fin d) k) : colL i ρ (colL j ρ' Y) = 0 := by sorry
