-- Prove2me | Theorems.hex_40.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_symm_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cptSet_symm_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:06:47.005124+00:00
-- url     : https://prove2.me/theorems/406d5a2b-279c-472c-b043-ab4c42020c06
-- title:
--   Giv: cpt Set symm mem
-- statement:
--   The Giv construction uses the cpt Set symm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L74-L78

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.cptSet_symm_mem (A : FinHolAtlas e X) (P : ChartPartition A) (K : Set X) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ cptSet A P K j) : (A.chart j).symm y ∈ K := by sorry
