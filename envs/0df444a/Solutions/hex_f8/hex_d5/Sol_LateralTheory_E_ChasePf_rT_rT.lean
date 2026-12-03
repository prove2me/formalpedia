-- Prove2me | solution 1 for LateralTheory.E.ChasePf.rT_rT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:08:43.25119+00:00
-- url     : https://prove2.me/submissions/9c6ceb9e-0f1d-423b-8b7b-82895f3d6e8e

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
import Theorems.hex_6f.hex_20.Thm_LateralTheory_E_ChasePf_psi_hom_fst
import Theorems.hex_cc.hex_da.Thm_LateralTheory_E_ChasePf_psi_hom_snd
import Theorems.hex_58.hex_af.Thm_LateralTheory_E_ChasePf_psi_inv_fst
import Theorems.hex_72.hex_99.Thm_LateralTheory_E_ChasePf_psi_inv_snd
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


attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_hom_fst
attribute [reassoc] LateralTheory.E.ChasePf.psi_hom_snd
attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_inv_fst
attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_inv_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
variable {J : Type} [SmallCategory J] (D : J ⥤ Scheme.{0}) (c : Cone D) (j0 : J) (W : (D.obj j0).Opens)
namespace LateralTheory.E.ChasePf
theorem _root_.solution {l' l k : J} (g' : l' ⟶ l) (g : l ⟶ k) (f : k ⟶ j0) (f' : l ⟶ j0) (f'' : l' ⟶ j0)
    (h : g ≫ f = f') (h' : g' ≫ f' = f'') :
    rT D j0 W g' f' f'' h' ≫ rT D j0 W g f f' h = rT D j0 W (g' ≫ g) f f'' (by rw [Category.assoc, h, h']) := by
  rw [← cancel_mono (Scheme.Opens.ι _)]
  simp [rT, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]
end LateralTheory.E.ChasePf
