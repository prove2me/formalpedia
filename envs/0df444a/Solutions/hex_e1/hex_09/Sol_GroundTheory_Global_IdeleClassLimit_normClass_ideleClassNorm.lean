-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.normClass_ideleClassNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:12.948076+00:00
-- url     : https://prove2.me/submissions/02cb1d41-4c1b-49a4-92d5-6af37b6a2f5d

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare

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
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
omit [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : IdeleClassGroup L.1) :
    normClass K L (FiniteSubfield.ideleClassNorm hKL.out c) = 1 := by
  change (QuotientGroup.mk (fixedEquiv K (FiniteSubfield.ideleClassNorm hKL.out c)) :
    tateZero IdeleClassLimit (K.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) L.openSubgroup) = 1
  rw [QuotientGroup.eq_one_iff, ← norm_fixedEquiv hKL.out c]
  exact ⟨_, rfl⟩
end GroundTheory.Global.IdeleClassLimit
