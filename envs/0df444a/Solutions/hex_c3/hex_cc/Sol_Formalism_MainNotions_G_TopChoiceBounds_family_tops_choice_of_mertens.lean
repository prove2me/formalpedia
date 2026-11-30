-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_tops_choice_of_mertens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:53.963521+00:00
-- url     : https://prove2.me/submissions/ab11c98d-4280-4bf5-81e1-ddc52f80d0bf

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
import Theorems.hex_9b.hex_6b.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtFTT_proved
import Theorems.hex_d3.hex_a3.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_tops_choice_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h6 : CornerGLContinuity.FamilyMaximaSpacing Fm) (hM : CornerGLContinuity.FamilyMertensBound Fm) :
    CornerGLContinuity.FamilyMaximaChoiceWithConstant Fm ∧ CornerGLContinuity.FamilyMaximaChoice Fm := stmtFTT_proved Fm h6 hM (family_tops_choice_holds Fm)
end Formalism.MainNotions.G.TopChoiceBounds
