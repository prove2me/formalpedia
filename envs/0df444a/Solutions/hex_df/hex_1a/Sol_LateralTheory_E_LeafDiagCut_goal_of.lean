-- Prove2me | solution 1 for LateralTheory.E.LeafDiagCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:53.263258+00:00
-- url     : https://prove2.me/submissions/32497855-f02b-473a-90eb-be7f6829a7db

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Definitions.hex_16.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
import Theorems.hex_9e.hex_84.Thm_LateralTheory_E_LeafDiagCut_hkPull_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiagCut
namespace LateralTheory.E.LeafDiagCut
theorem _root_.solution (h1 : LeafConeExact) (h2 : LeafThomRel) : E8.LeafDiag := by
  intro B q _ k _ _ hq X p _ d _
  have hcl : IsClosed (Set.range (pullback.diagonal p)) := (pullback.diagonal p).isClosedEmbedding.isClosed_range
  let W0 : (pullback p p).Opens := ⟨(Set.range (pullback.diagonal p))ᶜ, hcl.isOpen_compl⟩
  obtain ⟨θ, hθ⟩ := h2 B q k hq p d W0 rfl
  refine ⟨HK.pull (ZMod q) (mappingCone.inr ((chains _).map (sch.map W0.ι))) (tw q d) (2 * d) θ, ?_, ?_⟩
  · intro W hW
    have hWW : W = W0 := TopologicalSpace.Opens.ext hW
    subst hWW
    exact (h1 _ _ _ _ _).mpr ⟨θ, rfl⟩
  · intro x hx U hU c hc
    obtain ⟨g, hg, hr⟩ := hθ x hx U hU
    obtain ⟨r, rfl⟩ := (h1 _ _ _ _ c).mp hc
    obtain ⟨m, rfl⟩ := hr r
    refine ⟨m, ?_⟩
    rw [map_zsmul]
    congr 1
    show _ = HK.pull _ _ _ _ (HK.pull _ _ _ _ θ)
    rw [← hkPull_comp, ← hkPull_comp]
    congr 1
    simp [mappingCone.map]
end LateralTheory.E.LeafDiagCut
