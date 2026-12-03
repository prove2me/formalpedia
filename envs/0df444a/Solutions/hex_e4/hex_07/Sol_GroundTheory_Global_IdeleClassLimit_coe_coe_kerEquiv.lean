-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:04:27.488173+00:00
-- url     : https://prove2.me/submissions/79a8562d-9cdc-4c0e-a5bc-c05b47da3a66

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
open FiniteSubfield GroundTheory.LocalField
variable {F E : FiniteSubfield} [hFE : Fact (F ≤ E)]
  [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : (tateNorm (E.1 ≃ₐ[F.1] E.1) (IdeleClassGroup E.1)).ker) :
    ((kerEquiv c : fixedModule IdeleClassLimit E.1.fixingSubgroup) : IdeleClassLimit) = of E c :=
  rfl
end GroundTheory.Global.IdeleClassLimit
