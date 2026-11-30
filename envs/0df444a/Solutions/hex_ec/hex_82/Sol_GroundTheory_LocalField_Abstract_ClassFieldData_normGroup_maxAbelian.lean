-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_maxAbelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:29.768154+00:00
-- url     : https://prove2.me/submissions/dcd2ef6c-3b47-4a6a-807f-562bf473260e

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_ac.hex_f5.Thm_GroundTheory_LocalField_Abstract_mem_maxAbelian
import Theorems.hex_41.hex_93.Thm_GroundTheory_LocalField_Abstract_maxAbelian_le
import Theorems.hex_e1.hex_03.Thm_GroundTheory_LocalField_Abstract_le_maxAbelian
import Theorems.hex_e7.hex_b4.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_maxAbelian
import Theorems.hex_71.hex_8c.Thm_GroundTheory_LocalField_Abstract_normGroup_mono
import Theorems.hex_16.hex_82.Thm_GroundTheory_LocalField_Abstract_exists_openSubgroup_normal_le
import Theorems.hex_69.hex_68.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_reciprocity_mk_eq
import Theorems.hex_dc.hex_47.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_of_le
import Theorems.hex_05.hex_92.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_mem_normGroup_iff_of_reciprocity
import Theorems.hex_42.hex_cf.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_galRestrict
import Theorems.hex_72.hex_74.Thm_GroundTheory_LocalField_Abstract_galRestrict_mk
import Theorems.hex_1f.hex_29.Thm_GroundTheory_LocalField_Abstract_normTateZero_mk
import Theorems.hex_65.hex_31.Thm_GroundTheory_LocalField_Abstract_norm_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable {K L : OpenSubgroup G}
include D hax
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hLK : L ≤ K) :
    normGroup A K (maxAbelian hLK) = normGroup A K L := by
  refine le_antisymm ?_ (normGroup_mono (le_maxAbelian hLK) (maxAbelian_le hLK))
  obtain ⟨N, hNL, hN⟩ := exists_openSubgroup_normal_le L
  have hNK : N ≤ K := hNL.trans hLK
  have hM := isAbelianExtension_maxAbelian hLK
  have := hM.normal
  have := hN
  rintro a ⟨m, rfl⟩
  obtain ⟨x, hx⟩ := D.exists_reciprocity_mk_eq hax hNK
    (norm A (K : Subgroup G) (maxAbelian hLK : Subgroup G) m)
  have hxM : (x : G) ∈ (maxAbelian hLK : Subgroup G) :=
    (D.mem_normGroup_iff_of_reciprocity hax hM
      (D.reciprocity_mk_of_le hax hNK hM.le (hNL.trans (le_maxAbelian hLK)) x _ hx)).1 ⟨m, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ((mem_maxAbelian hLK x).1 hxM)

  have hz1 : D.reciprocity hNK hax (z : (K : Subgroup G) ⧸ (N : Subgroup G).subgroupOf K) = 1 :=
    MonoidHom.mem_ker.1
      (Abelianization.commutator_subset_ker ((D.reciprocity hNK hax).comp (QuotientGroup.mk' _)) hz)

  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (D.reciprocity hNL hax
    ((⟨y, hy⟩ : (L : Subgroup G)) : (L : Subgroup G) ⧸ (N : Subgroup G).subgroupOf L))
  have e := D.reciprocity_galRestrict hax hNK hNL hLK le_rfl
    ((⟨y, hy⟩ : (L : Subgroup G)) : (L : Subgroup G) ⧸ (N : Subgroup G).subgroupOf L)
  rw [galRestrict_mk, ← hb, normTateZero_mk] at e
  have e' : D.reciprocity hNK hax (y : (K : Subgroup G) ⧸ (N : Subgroup G).subgroupOf K) =
      (norm A (K : Subgroup G) (L : Subgroup G) b : tateZero A (K : Subgroup G) (N : Subgroup G)) := e
  rw [QuotientGroup.mk_mul, map_mul, hz1, mul_one, e'] at hx
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 hx
  refine ⟨b * norm A (L : Subgroup G) (N : Subgroup G) c, ?_⟩
  rw [map_mul, norm_norm hNL hLK, hc, mul_inv_cancel_left]
end GroundTheory.LocalField.Abstract.ClassFieldData
