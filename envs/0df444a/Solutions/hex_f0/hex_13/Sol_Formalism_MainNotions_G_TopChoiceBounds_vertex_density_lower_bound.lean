-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.vertex_density_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:18.956819+00:00
-- url     : https://prove2.me/submissions/f9b0e965-d78c-42da-aa6e-dfa67703ead5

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
import Theorems.hex_e7.hex_4c.Thm_Formalism_MainNotions_G_TopChoiceBounds_initial_constant_bounds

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
theorem _root_.solution (X : Inst D L) (K : Consts) (Ce S : ℝ) (H : bt_H D L K Ce S) (p : ℕ) (t0 : HH D) (O : bt_O L X S p t0) :
    (addOrderOf (hP D p) : ℝ) * cG L ≤ (Nv X p t0 : ℝ) * (L.sc.a / p) := by
  have hS := H.forty_le_bound
  have hN0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := by linarith only [O.N1]
  have p3 : S ^ 3 ≤ S ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc (addOrderOf (hP D p) : ℝ) * cG L ≤ (S * S * (Nv X p t0 : ℝ)) * S :=
        mul_le_mul O.nN H.c (initial_constant_bounds K Ce S H).2.2 (by positivity)
    _ = (Nv X p t0 : ℝ) * S ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans p3 O.SB) hN0
end Formalism.MainNotions.G.TopChoiceBounds
