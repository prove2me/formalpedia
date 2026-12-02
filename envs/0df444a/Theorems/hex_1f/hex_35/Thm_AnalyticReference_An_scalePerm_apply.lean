-- Prove2me | Theorems.hex_1f.hex_35.Thm_AnalyticReference_An_scalePerm_apply
-- name    : AnalyticReference.An.scalePerm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:22:41.550723+00:00
-- url     : https://prove2.me/theorems/1f35ce00-311d-57b9-b750-704696041f0e
-- title:
--   An: scale Perm apply
-- statement:
--   The An construction uses the scale Perm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ExistsPermFirst.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ExistsPermFirst.lean#L70-L71

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_73.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPointStatement
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedChartSectionFormStatement
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem AnalyticReference.An.scalePerm_apply (δ : ℝ) (hδ : 0 < δ) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℂ) (i : Fin n) :
    scalePerm δ hδ σ t i = (δ : ℂ) * t (σ i) := by sorry
