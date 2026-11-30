-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.gluing_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:14.423236+00:00
-- url     : https://prove2.me/submissions/7e58755c-5819-4f17-8adc-5750ba201c15

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_48.hex_f6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_VV_sub
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_sig_le
import Theorems.hex_5e.hex_19.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_IM_of_Ulow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (K : Consts) : CornerGLContinuity.LatticeGrowthOfGrowthHypotheses D L K := by
  classical
  rintro X Y ⟨hU, _, hS, hLP, hE, hSat, ⟨hm, hx⟩, hS1⟩
  refine ⟨?_, fun hT hTied u w hg => bg_IM_of_Ulow X Y K (AuxBlock8.lowU D) hU hT hTied u w hg⟩
  intro hT hTied u w hg p G Mram
  obtain ⟨_, _, _, _, hinj, hrep⟩ := hTied u w hg
  have hsub := bg_VV_sub X K (aL L) (bL L) p
  have h12 := hS u w hg (8 * (Dp K L p + 1)) (hE u w hg) hm (hinj.mono (by exact_mod_cast hsub))
    (hLP hT hTied u w hg) (hSat u w hg) (bg_sig_le X K (aL L) (bL L) p hx)
  exact ⟨h12.1, h12.2, hS1 hT hTied u w hg⟩
end Formalism.MainNotions.G.TopChoiceBounds
