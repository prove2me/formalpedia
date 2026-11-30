-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:31.29522+00:00
-- url     : https://prove2.me/submissions/38170066-2d3c-480a-afa5-48986c8712cf

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison
namespace GroundTheory.Heights₂.Heights.SheetFormComparison
theorem _root_.solution {D : ℕ} {f g : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (h : f =ᶠ[𝓝 y] g) :
    hessC f y = hessC g y := by
  unfold hessC
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
end GroundTheory.Heights₂.Heights.SheetFormComparison
