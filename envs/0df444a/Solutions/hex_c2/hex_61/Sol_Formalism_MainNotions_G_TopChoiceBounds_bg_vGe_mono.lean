-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_vGe_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:09.55055+00:00
-- url     : https://prove2.me/submissions/018f3844-1e76-4cca-98ec-116a3067d268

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
import Theorems.hex_ea.hex_d0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_scale_mono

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
variable {p : ℕ} (G : GAtP p) {V : Type} [AddCommGroup V] [Module G.Kf V] [Module G.O V] [IsScalarTower G.O G.Kf V]
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution [IsFractionRing G.O G.Kf] (N : Submodule G.O V) (F : V) {g g' : ℝ} (hg : g' ≤ g)
    (h : vGeLat G N F g) : vGeLat G N F g' := by
  obtain ⟨ϖ, hϖ, hF⟩ := h
  refine ⟨ϖ, hϖ, bg_scale_mono hϖ ?_ N hF⟩
  apply Int.ceil_le_ceil
  exact mul_le_mul_of_nonneg_right hg (by unfold vUnit; positivity)
end Formalism.MainNotions.G.TopChoiceBounds
