-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.eq_reciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:01.470492+00:00
-- url     : https://prove2.me/submissions/b6054f0b-85bd-4932-b7f5-9cb6ad6356c5

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_f1.hex_43.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_abelianizationRestrict_reciprocityLimit
import Theorems.hex_61.hex_c0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_ext_abelianizationRestrict
import Theorems.hex_74.hex_8d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_injective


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
variable (K : OpenSubgroup G)
variable {K}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution {a : fixedModule A (K : Subgroup G)}
    {σ : TopologicalAbelianization (K : Subgroup G)}
    (h : ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L)
      [((L : Subgroup G).subgroupOf K).Normal],
      D.reciprocity hL.le hax (abelianizationRestrict hL σ) =
        (a : tateZero A (K : Subgroup G) (L : Subgroup G))) :
    σ = D.reciprocityLimit hax K a := by
  refine ext_abelianizationRestrict fun L hL _ => D.reciprocity_injective hax hL ?_
  rw [h L hL, D.reciprocity_abelianizationRestrict_reciprocityLimit hax hL]
end GroundTheory.LocalField.Abstract.ClassFieldData
