-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_eq_normGroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:07.431501+00:00
-- url     : https://prove2.me/submissions/9a4ccc8b-9d60-46bf-9c6b-eb46f2164910

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_a5.hex_ed.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_normGroup_le_normGroup_iff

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
theorem _root_.solution (hL : IsAbelianExtension K L) (hL' : IsAbelianExtension K L') :
    normGroup A K L = normGroup A K L' ↔ L = L' := by
  rw [le_antisymm_iff, le_antisymm_iff, D.normGroup_le_normGroup_iff hax hL hL',
    D.normGroup_le_normGroup_iff hax hL' hL]
end GroundTheory.LocalField.Abstract.ClassFieldData
