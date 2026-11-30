-- Prove2me | solution 1 for LateralTheory.E.H1MultiplicativeGroup.kerH_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:01.436289+00:00
-- url     : https://prove2.me/submissions/f9e99866-b70d-496d-b1aa-dbfd9c51e1a2

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H1MultiplicativeGroup
attribute [instance] Cov.cr Cov.alg Cov.et Cov.ff
namespace LateralTheory.E.H1MultiplicativeGroup
theorem _root_.solution (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) : kerH A U ≤ kerH A V := by
  intro x hx
  simp only [kerH, AddMonoidHom.mem_ker] at hx ⊢
  have h : spMap (algebraMap A V.B) = spMap (g : U.B →+* V.B) ≫ spMap (algebraMap A U.B) := by
    simp only [spMap]
    rw [← Functor.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  rw [h, pull_comp, hx, map_zero]
end LateralTheory.E.H1MultiplicativeGroup
