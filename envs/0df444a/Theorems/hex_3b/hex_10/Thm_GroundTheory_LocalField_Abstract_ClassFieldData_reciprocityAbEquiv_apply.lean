-- Prove2me | Theorems.hex_3b.hex_10.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_apply
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:49.086056+00:00
-- url     : https://prove2.me/theorems/3b10c41e-fb5a-45ff-8160-616187f7ac8b
-- title:
--   Class Field Data: reciprocity Ab Equiv apply
-- statement:
--   The Class Field Data construction uses the reciprocity Ab Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Isomorphism.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Isomorphism.lean#L146-L148

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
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
open ProfiniteInteger MulAction
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  {D : ClassFieldData G A}
variable {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
  (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]

theorem GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_apply (z : Abelianization ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) :
    D.reciprocityAbEquiv hLK hax z = D.reciprocityAb hLK hax z := by sorry
