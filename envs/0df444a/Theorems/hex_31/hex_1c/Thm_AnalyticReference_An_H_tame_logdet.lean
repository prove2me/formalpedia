-- Prove2me | Theorems.hex_31.hex_1c.Thm_AnalyticReference_An_H_tame_logdet
-- name    : AnalyticReference.An.H.tame_logdet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:14.910593+00:00
-- url     : https://prove2.me/theorems/311ce376-d204-47e0-b75d-d29813076b87
-- title:
--   H: tame logdet
-- statement:
--   The H construction uses the tame logdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogdet.lean#L32-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogdet.lean#L32-L143

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_8b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPuncturedStatement
import Definitions.hex_7a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBoundStatement
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_4e.hex_da.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogdet
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix
open scoped ComplexOrder
variable {n a : ℕ}

theorem AnalyticReference.An.H.tame_logdet {a₀ k r : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a₀ k Λ)
    (U : Fin r → (Fin n → ℂ) → Fin k → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 1)) (hli : LinearIndependent ℂ fun j => U j 0)
    (ha : ∀ i : Fin n, (i : ℕ) < a₀ → ((π.symm i : Fin n) : ℕ) < a) :
    Tame a fun t => Real.log (HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π t)).det.re := by sorry
