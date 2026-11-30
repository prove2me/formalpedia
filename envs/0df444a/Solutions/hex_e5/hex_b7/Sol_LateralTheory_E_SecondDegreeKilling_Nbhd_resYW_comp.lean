-- Prove2me | solution 1 for LateralTheory.E.SecondDegreeKilling.Nbhd.resYW_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:45:12.974979+00:00
-- url     : https://prove2.me/submissions/e4767348-974e-4968-b467-01cd9c7c6c4f

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_88.hex_1c.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_resY_comp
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
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp
namespace LateralTheory.E.SecondDegreeKilling.Nbhd
theorem _root_.solution {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) {U U' U'' : B.Etale} (c : U'' ⟶ U') (a : U' ⟶ U) :
    resYW p ι (c ≫ a) = resYW p ι c ≫ resYW p ι a := by
  apply pullback.hom_ext
  · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    first | simp [resY_comp] | (rw [resY_comp, Category.assoc])
  · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    first | simp [resY_comp] | (rw [Category.assoc]; rfl)
end LateralTheory.E.SecondDegreeKilling.Nbhd
