-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bl_Nv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:26.025802+00:00
-- url     : https://prove2.me/submissions/0676a879-a978-4258-a586-18ba4c2db91a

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
theorem _root_.solution (X : Inst D L) (p : ℕ) (t0 : HH D) : Nv X p t0 ≤ nP D p := by
  classical
  have hpos : 0 < addOrderOf (stepP D p) := addOrderOf_pos _
  have hsub : topsOn X p t0 ⊆
      (Finset.range (addOrderOf (stepP D p))).image (fun i : ℕ => t0 + i • stepP D p) := by
    intro t ht
    obtain ⟨_, hb⟩ := Finset.mem_filter.1 ht
    obtain ⟨i, hi⟩ := X.bs_orb (stepP D p) t
    rw [hb] at hi
    refine Finset.mem_image.2 ⟨i % addOrderOf (stepP D p), Finset.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
    rw [mod_addOrderOf_nsmul, hi]
  have h1 : Nv X p t0 ≤ addOrderOf (stepP D p) := by
    unfold Nv
    calc (topsOn X p t0).card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range (addOrderOf (stepP D p))).card := Finset.card_image_le
      _ = _ := Finset.card_range _
  refine le_trans h1 ?_
  unfold stepP nP
  split_ifs
  · omega
  · exact le_rfl
end Formalism.MainNotions.G.TopChoiceBounds
