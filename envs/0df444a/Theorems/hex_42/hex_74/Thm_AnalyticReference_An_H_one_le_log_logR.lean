-- Prove2me | Theorems.hex_42.hex_74.Thm_AnalyticReference_An_H_one_le_log_logR
-- name    : AnalyticReference.An.H.one_le_log_logR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:59.13234+00:00
-- url     : https://prove2.me/theorems/427423d9-3977-55d9-8526-e4bc46e9d9f1
-- title:
--   H: one le log log R
-- statement:
--   The H construction uses the one le log log R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L31-L34

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.H.one_le_log_logR {t : Fin n → ℂ} (ht : ‖t‖ < 1) (h : ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) :
    1 ≤ Real.log (logR a t) := by sorry
