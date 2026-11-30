-- Prove2me | solution 1 for ClassicalSVK.classicalToDirected_comp_directedToClassical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:56:00.260485+00:00
-- url     : https://prove2.me/submissions/d7b7376c-a353-4b90-9c19-7a366fe54ea8

import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
import Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
import Theorems.hex_58.hex_13.Thm_ClassicalSVK_directedClassToPathClass_pathClassToDirectedClass
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped FundamentalCategory
universe u
open ClassicalSVK
variable {X : Type u} [TopologicalSpace X]
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_14
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
namespace ClassicalSVK
theorem _root_.solution :
    classicalToDirected (X := X) ⋙ directedToClassical (X := X) = 𝟭 (FundamentalGroupoid X) := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact directedClassToPathClass_pathClassToDirectedClass f
end ClassicalSVK
