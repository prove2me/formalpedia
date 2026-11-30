-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.index_normGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:32.78614+00:00
-- url     : https://prove2.me/submissions/35a4b68f-6178-432a-9138-bd4274982e06

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_isMulCommutative
import Theorems.hex_61.hex_66.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_bijective_of_isMulCommutative
import Theorems.hex_9e.hex_99.Thm_GroundTheory_LocalField_Abstract_card_quotient_eq_relIndex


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
variable {K L L' : OpenSubgroup G}
include D hax
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hL : IsAbelianExtension K L) :
    (normGroup A K L).index = (L : Subgroup G).relIndex K := by
  have := hL.normal
  have := hL.isMulCommutative
  rw [Subgroup.index_eq_card, ← card_quotient_eq_relIndex]
  exact (Nat.card_congr
    (Equiv.ofBijective _ (reciprocity_bijective_of_isMulCommutative (D := D) hL.le hax))).symm
end GroundTheory.LocalField.Abstract.ClassFieldData
