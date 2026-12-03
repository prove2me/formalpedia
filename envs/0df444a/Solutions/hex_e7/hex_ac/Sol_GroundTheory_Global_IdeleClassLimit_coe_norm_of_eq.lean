-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.coe_norm_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:05:14.578164+00:00
-- url     : https://prove2.me/submissions/d93cb2a1-b69e-46fb-9ec3-1cc3bba93ba6

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution {K L : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)} [(L.subgroupOf K).FiniteIndex]
    {F E : FiniteSubfield} (h : F ≤ E) (hK : K = F.1.fixingSubgroup) (hL : L = E.1.fixingSubgroup)
    (c : IdeleClassGroup E.1) (hc : of E c ∈ fixedModule IdeleClassLimit L) :
    (norm IdeleClassLimit K L ⟨of E c, hc⟩ : IdeleClassLimit) =
      of F (FiniteSubfield.ideleClassNorm h c) := by
  subst hK hL
  exact congrArg Subtype.val (norm_fixedEquiv h c)
end GroundTheory.Global.IdeleClassLimit
