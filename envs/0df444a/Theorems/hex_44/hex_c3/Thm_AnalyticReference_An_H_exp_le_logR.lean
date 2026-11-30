-- Prove2me | Theorems.hex_44.hex_c3.Thm_AnalyticReference_An_H_exp_le_logR
-- name    : AnalyticReference.An.H.exp_le_logR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:07:53.224285+00:00
-- url     : https://prove2.me/theorems/44c3747f-6366-5549-8f34-43b0c8e393ba
-- title:
--   H: exp le log R
-- statement:
--   The H construction uses the exp le log R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L11-L24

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

theorem AnalyticReference.An.H.exp_le_logR {t : Fin n → ℂ} (ht : ‖t‖ < 1) (h : ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) :
    Real.exp 1 ≤ logR a t := by sorry
