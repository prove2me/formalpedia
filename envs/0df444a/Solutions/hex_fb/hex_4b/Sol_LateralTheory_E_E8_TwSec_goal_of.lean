-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:30.316134+00:00
-- url     : https://prove2.me/submissions/ea21255d-ca3b-4a34-8404-636d124a7903

import Definitions.hex_a4.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSuppKillPfSec
import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Theorems.hex_52.hex_88.Thm_LateralTheory_E_E8_TwSec_sec_res
import Theorems.hex_45.hex_f9.Thm_LateralTheory_E_E8_TwSec_res_comp
import Theorems.hex_75.hex_75.Thm_LateralTheory_E_E8_TwSec_sec_zero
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec
namespace LateralTheory.E.E8.TwSec
theorem _root_.solution (h1 : LeafOfRingsLocSurj) (h2 : LeafOfRingsLocInj) (h3 : LeafTwPt) : LateralTheory.E.E8.LeafTwSecKill := by
  intro q _ X Z _ ι _ hq j s hs x hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨U, w, hw, ⟨u, hu⟩, t, ht⟩ := h1 (ZMod q) (twF q j) X s (ι z)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := ι) u z hu
  have hP : ofRings.sec (twF q j) _ (((twF q j).map (Scheme.Γ.map (pullback.fst w ι).op)).hom t) = 0 := by
    rw [← sec_res, ← ht]
    have e2 : Sec.res (F := tw q j) (pullback.fst w ι) (Sec.res w s) =
        Sec.res (F := tw q j) (pullback.snd w ι) (Sec.res ι s) := by
      rw [← res_comp, ← res_comp, pullback.condition]
    exact e2.trans (by rw [hs]; exact map_zero _)
  obtain ⟨V, v, hv, ⟨v0, hv0⟩, hV⟩ := h2 (ZMod q) (twF q j) _ _ hP p
  have hV' : ((twF q j).map (Scheme.Γ.map (v ≫ pullback.fst w ι).op)).hom t = 0 := by
    rw [op_comp, Functor.map_comp, Functor.map_comp]
    exact hV
  obtain ⟨W, w', hw', hu', hW⟩ := h3 q j U u t V (v ≫ pullback.fst w ι) v0 (by simp [hv0, hp1]) hV'
  haveI := hw; haveI := hw'
  refine ⟨W, w' ≫ w, inferInstance, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hu'
    exact ⟨a, by simp [ha, hu]⟩
  · rw [res_comp]
    have e := sec_res (twF q j) w' t
    rw [hW] at e
    exact (congrArg (Sec.res w') ht).trans (e.trans (sec_zero _ _))
end LateralTheory.E.E8.TwSec
