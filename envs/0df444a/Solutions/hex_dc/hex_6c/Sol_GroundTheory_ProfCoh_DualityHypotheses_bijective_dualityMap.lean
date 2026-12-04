-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.bijective_dualityMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:03:55.343363+00:00
-- url     : https://prove2.me/submissions/d0f78679-1c52-42f2-baf0-551b087a981b

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_27.hex_fb.Thm_GroundTheory_ProfCoh_DualityHypotheses_groupDualityHypotheses
import Theorems.hex_77.hex_f5.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_dualityMap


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution (U : OpenSubgroup G) (M : Rep.{u} (ULift.{u} ℤ) (U : Subgroup G))
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) {r s : ℕ} (h : r + s = 2) :
    Function.Bijective
      (dualityMap (Rep.res (U : Subgroup G).subtype D) h (H.t U).toAddMonoidHom M) :=
  (H.groupDualityHypotheses U).bijective_dualityMap M hM h
end GroundTheory.ProfCoh.DualityHypotheses
