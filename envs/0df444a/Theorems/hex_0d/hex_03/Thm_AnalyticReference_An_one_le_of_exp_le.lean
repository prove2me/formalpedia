-- Prove2me | Theorems.hex_0d.hex_03.Thm_AnalyticReference_An_one_le_of_exp_le
-- name    : AnalyticReference.An.one_le_of_exp_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:34.016134+00:00
-- url     : https://prove2.me/theorems/0d0316f5-181f-5ce3-acf2-cd9f9a59f8f3
-- title:
--   An: one le of exp le
-- statement:
--   The An construction uses the one le of exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/SmoothOnOfTame.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/SmoothOnOfTame.lean#L23-L26

import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem AnalyticReference.An.one_le_of_exp_le {r : ℝ} (h : Real.exp 1 ≤ r) : 1 ≤ r ∧ 1 ≤ Real.log r := by sorry
