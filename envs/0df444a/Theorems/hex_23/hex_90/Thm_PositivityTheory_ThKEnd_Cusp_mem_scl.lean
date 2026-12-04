-- Prove2me | Theorems.hex_23.hex_90.Thm_PositivityTheory_ThKEnd_Cusp_mem_scl
-- name    : PositivityTheory.ThKEnd.Cusp.mem_scl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:00.577994+00:00
-- url     : https://prove2.me/theorems/2390da35-1f73-5bec-b712-bc34c61607fc
-- title:
--   Cusp: mem scl
-- statement:
--   The Cusp construction uses the mem scl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L86-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L86-L86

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
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]

theorem PositivityTheory.ThKEnd.Cusp.mem_scl {a : k} {Λ : AddSubgroup V} {v : V} : v ∈ scl a Λ ↔ a⁻¹ • v ∈ Λ := by sorry
