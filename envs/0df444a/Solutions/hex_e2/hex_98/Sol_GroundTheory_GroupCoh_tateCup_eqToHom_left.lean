-- Prove2me | solution 1 for GroundTheory.GroupCoh.tateCup_eqToHom_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:41.074587+00:00
-- url     : https://prove2.me/submissions/45c8afda-0140-4f39-8469-e25e5ee548e3

import Mathlib
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Definitions.hex_19.hex_79.Def_GroundTheory_TateCohomology_TateCupUnit
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Theorems.hex_de.hex_41.Thm_GroundTheory_GroupCoh_augCocycle_apply
import Theorems.hex_9a.hex_6a.Thm_GroundTheory_GroupCoh_coe_invariantsLE
import Theorems.hex_c8.hex_bf.Thm_GroundTheory_GroupCoh_coe_invariantsTransport
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_GroupCoh_coe_transferInv
import Theorems.hex_39.hex_b3.Thm_GroundTheory_GroupCoh_coindConst_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_ee.hex_58.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__c9c9f6b83d2f
import Theorems.hex_6a.hex_98.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__d7360f095d2c
import Theorems.hex_e7.hex_6d.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__f61122e4f661
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_d0.hex_66.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____2eb40945c3eb
import Theorems.hex_76.hex_a4.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____538251148457
import Theorems.hex_3e.hex_cd.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____b79bf12ff0ad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.augCocycle_apply
attribute [local simp] GroundTheory.GroupCoh.coe_invariantsLE
attribute [local simp] GroundTheory.GroupCoh.coe_invariantsTransport
attribute [local simp] GroundTheory.GroupCoh.coe_transferInv
attribute [local simp] GroundTheory.GroupCoh.coindConst_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__c9c9f6b83d2f
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__d7360f095d2c
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__f61122e4f661
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____2eb40945c3eb
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____538251148457
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____b79bf12ff0ad



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Limits Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution {A B : Rep.{u} k G} {p p' q r r' : ℤ} (hp : p = p') (hr : r = r')
    (h : p + q = r) (h' : p' + q = r') (a : tateCohomology A p) (b : tateCohomology B q) :
    (eqToHom (congrArg (tateCohomology (A ⊗ B)) hr)).hom (tateCup p q A B r h a b) =
      tateCup p' q A B r' h' ((eqToHom (congrArg (tateCohomology A) hp)).hom a) b := by
  subst hp hr
  simp
end GroundTheory.GroupCoh
