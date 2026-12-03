-- Prove2me | Theorems.hex_26.hex_79.Thm_PositivityTheory_Xgp_c_bm_exists_local_imm_chart
-- name    : PositivityTheory.Xgp.c_bm_exists_local.imm_chart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:18:32.763566+00:00
-- url     : https://prove2.me/theorems/26796db6-73fd-5d29-8b44-4b44ecf7f548
-- title:
--   c bm exists local: imm chart
-- statement:
--   The c bm exists local construction uses the imm chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticRecentre.lean#L26-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticRecentre.lean#L26-L109

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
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
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.Xgp.c_bm_exists_local.imm_chart {P : Ideal (MRing ι)} {D : ℕ} (R : AnLogRes P ⊤ D) (x : R.X) (j : Fin R.A.n) (y : Fin D → ℂ)
    (hyt : y ∈ (R.A.chart j).target) (hxU : (R.A.chart j).symm y ∈ R.U x) (w : Fin D → ℂ) (c : K → ℂ)
    (hc : fderiv ℂ (fun y' => R.lift x ((R.A.chart j).symm y')) y w =
      torusSmul c (R.lift x ((R.A.chart j).symm y))) : w = 0 := by sorry
