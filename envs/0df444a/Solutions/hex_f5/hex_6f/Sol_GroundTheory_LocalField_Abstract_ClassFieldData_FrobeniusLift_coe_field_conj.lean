-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.FrobeniusLift.coe_field_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:18.533958+00:00
-- url     : https://prove2.me/submissions/eda19138-3eb2-4745-871c-5e298c7ae72f

import Mathlib
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Theorems.hex_28.hex_ae.Thm_GroundTheory_LocalField_Abstract_map_conj_frobeniusClosure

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
open ProfiniteInteger
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type*} [CommGroup A] [MulDistribMulAction G A] {D : ClassFieldData G A}
variable [TotallyDisconnectedSpace G]
namespace GroundTheory.LocalField.Abstract.ClassFieldData
namespace FrobeniusLift
theorem _root_.solution (ρ : G) {K L : OpenSubgroup G} (hLK : L ≤ K)
    [((L : Subgroup G).subgroupOf K).Normal] (s : D.FrobeniusLift K) :
    (((s.conj ρ).field (conjOpen ρ L) (conjOpen_mono ρ hLK) : OpenSubgroup G) : Subgroup G) =
      ((s.field L hLK : OpenSubgroup G) : Subgroup G).map (MulAut.conj ρ).toMonoidHom :=
  (map_conj_frobeniusClosure D.deg (L : Subgroup G) s.elt ρ).symm
end FrobeniusLift
end GroundTheory.LocalField.Abstract.ClassFieldData
