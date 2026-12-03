-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.analytic_uncentre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T21:19:26.773152+00:00
-- url     : https://prove2.me/submissions/d7bd3705-cd5d-4d31-8020-7cf17ec778b0

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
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
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution {n : ℕ} (w₀ : Fin n → ℂ) (ρ : ℝ) (π : Equiv.Perm (Fin n)) (t : Fin n → ℂ) :
    AnalyticAt ℂ (uncentre w₀ ρ π) t := by
  unfold uncentre
  refine analyticAt_pi_iff.mpr fun i => ?_
  exact analyticAt_const.mul
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (π.symm i)).analyticAt t).sub analyticAt_const)
end PositivityTheory.Xgp.c_bm_exists_local
