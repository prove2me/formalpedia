-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.mk_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:15.578046+00:00
-- url     : https://prove2.me/submissions/531e20e6-ec3d-4b12-8875-7df5f16f9681

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups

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
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution [((L : Subgroup G).subgroupOf K).Normal] (x : (K : Subgroup G)) :
    (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) = 1 ↔ (x : G) ∈ (L : Subgroup G) :=
  (QuotientGroup.eq_one_iff x).trans Subgroup.mem_subgroupOf
end GroundTheory.LocalField.Abstract.ClassFieldData
