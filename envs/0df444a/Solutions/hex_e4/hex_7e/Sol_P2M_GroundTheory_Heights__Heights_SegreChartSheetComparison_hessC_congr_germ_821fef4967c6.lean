-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:26.32244+00:00
-- url     : https://prove2.me/submissions/78e9abc6-9cf2-45cd-9670-d77baee18dba

import Mathlib
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Definitions.hex_13.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartSheetCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm pot segre)
open ComplexSets Matrix Filter Topology
open GroundTheory.Heights₂.Heights.SegreChartSheetComparison
namespace GroundTheory.Heights₂.Heights.SegreChartSheetComparison
theorem _root_.solution {D : ℕ} {f g : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (h : f =ᶠ[𝓝 y] g) :
    ReciprocityTheory.AnForm.hessC f y = ReciprocityTheory.AnForm.hessC g y := by
  unfold ReciprocityTheory.AnForm.hessC
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
end GroundTheory.Heights₂.Heights.SegreChartSheetComparison
