-- Prove2me | Theorems.hex_0e.hex_8b.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_dirDeriv
-- name    : GlobalTheory.CompanionTheory.Loj.analyticAt_dirDeriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:36.631845+00:00
-- url     : https://prove2.me/theorems/0e8b59b2-095d-436e-a602-ddb9663b4bf1
-- title:
--   Loj: analytic At dir Deriv
-- statement:
--   The Loj construction uses the analytic At dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L67-L69

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CompanionTheory.Loj.analyticAt_dirDeriv (v : E) {h : E → ℂ} {y : E} (hh : AnalyticAt ℂ h y) :
    AnalyticAt ℂ (dirDeriv v h) y := by sorry
