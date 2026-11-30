-- Prove2me | solution 1 for LateralTheory.E.L_sch_clsPfYon.yon_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:13.507767+00:00
-- url     : https://prove2.me/submissions/00092b4a-358c-472d-9f89-bfe7e00f860b

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
import Theorems.hex_c4.hex_07.Thm_LateralTheory_E_L_sch_clsPfYon_yon_gen
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d1.hex_d2.Thm_LateralTheory_E_LeafKumSpecPf_freeGen_res
import Theorems.hex_80.hex_cb.Thm_LateralTheory_E_LeafKumSpecPf_sec_res_map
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
open LateralTheory LateralTheory.E LateralTheory.E.L_sch_clsPfYon
variable (R : Type) [CommRing R]
namespace LateralTheory.E.L_sch_clsPfYon
theorem _root_.solution {G : Shv R} {X : Scheme.{0}} (z : Sec G X) (U : Scheme.{0}) (g : U ⟶ X) :
    Sec.map (yon R G X z) (freeGen R _ U g) = Sec.res g z := by
  have hg : freeGen R (yoneda.obj X) U g = Sec.res g (freeGen R _ X (𝟙 X)) := by
    rw [LateralTheory.E.LeafKumSpecPf.freeGen_res]
    simp
  rw [hg, ← LateralTheory.E.LeafKumSpecPf.sec_res_map, yon_gen]
end LateralTheory.E.L_sch_clsPfYon
