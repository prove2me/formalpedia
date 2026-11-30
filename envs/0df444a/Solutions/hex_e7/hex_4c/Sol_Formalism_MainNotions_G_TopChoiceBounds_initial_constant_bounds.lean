-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.initial_constant_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:58:08.665434+00:00
-- url     : https://prove2.me/submissions/8747e142-cd6c-4a5e-8596-53925108292d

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
import Theorems.hex_db.hex_05.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_chain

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
theorem _root_.solution (K : Consts) (Ce S : ℝ) (H : bt_H D L K Ce S) : c0num L ≤ 3 * L.sc.b' ∧ 0 ≤ c0num L ∧ 0 ≤ cG L := by
  have hc0' : 0 ≤ cG L := by unfold cG; have := L.Sc_pos; linarith
  have hS := H.forty_le_bound
  have hb : 0 ≤ L.sc.b' := le_trans (by positivity) H.b'
  refine ⟨?_, by unfold c0num; positivity, hc0'⟩
  unfold c0num
  have h2 := H.c
  have h3 := H.b'
  have c1 := bt_chain hS 1
  norm_num at c1
  have p2 : S ^ 2 ≤ S ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
