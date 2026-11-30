-- Prove2me | Theorems.hex_29.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_compact
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cptSet_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:12.339554+00:00
-- url     : https://prove2.me/theorems/29f01186-95f6-4814-a30b-679f5c023aed
-- title:
--   Giv: cpt Set compact
-- statement:
--   The Giv construction uses the cpt Set compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L85-L88

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.cptSet_compact [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A) {K : Set X}
    (hK : IsClosed K) (j : Fin A.n) : IsCompact (cptSet A P K j) := by sorry
