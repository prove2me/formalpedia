-- Prove2me | Theorems.hex_0a.hex_ba.Thm_AnalyticReference_An_PshAt0_congr
-- name    : AnalyticReference.An.PshAt0.congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:44:49.228347+00:00
-- url     : https://prove2.me/theorems/0abad3ba-3a6a-55c8-a542-122514c27292
-- title:
--   Psh At0: congr
-- statement:
--   The Psh At0 construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L46-L47

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_61.hex_e5.Thm_AnalyticReference_An_H_congr
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.PshAt0.congr (hf : PshAt0 f) (h : g =ᶠ[𝓝 0] f) : PshAt0 g := by sorry
