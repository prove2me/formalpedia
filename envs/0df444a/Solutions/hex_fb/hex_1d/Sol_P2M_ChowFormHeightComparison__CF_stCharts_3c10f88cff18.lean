-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_stCharts_3c10f88cff18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:10:20.689256+00:00
-- url     : https://prove2.me/submissions/2391858a-312b-4409-9943-0af8a0ed38fd

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinateNearGenericPoint
import Definitions.hex_1c.hex_8b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_StCharts
import Theorems.hex_8e.hex_7b.Thm_P2M_ChowFormHeightComparison__CF_H_eval__coords_eq_zero_e3feb011bd47
import Theorems.hex_ec.hex_4f.Thm_P2M_ChowFormHeightComparison__CF_H_exists_form_a2d1f40e5fd0
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_AlgChart_exists_etale_coords
import Theorems.hex_9b.hex_52.Thm_GlobalTheory_AlgChart_exists_of_etale
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f4.hex_0d.Thm_GlobalTheory_GenericEtale_exists_etale_coords
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂.CF.H
namespace ChowFormHeightComparison₂.CF
theorem _root_.solution (h1 : ChowFormHeightComparison₂.CF.StPts) : ChowFormHeightComparison₂.CF.StCharts := by
  intro K _ _ Z _ p B m s e hE hX
  have := hX.isNoetherian
  obtain ⟨U, x, hU, hg, hx⟩ := GlobalTheory.GenericEtale.exists_etale_coords hX
  obtain ⟨n, q, h₁, h₂, h₃⟩ := exists_form h1 hE U hg
  refine ⟨n, q, h₁, h₂, fun σ y hy => ?_⟩
  have hy' : y ∈ ptsIn p σ U := mem_ptsIn.2 (by_contra fun h => hy (eval₂_coords_eq_zero hE.isLB y (h₃ _ h)))
  obtain ⟨c, hc, -⟩ := AlgChart.exists_of_etale hU x hx hy'
  exact ⟨c, hc⟩
end ChowFormHeightComparison₂.CF
