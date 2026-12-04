-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.ideleClassEquiv_ratRingEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:16.559478+00:00
-- url     : https://prove2.me/submissions/28bd143c-112b-448f-8506-c0560b3e2819

import Mathlib
import Definitions.hex_bf.hex_e4.Def_GroundTheory_GlobalFields_IdeleClassGroup_NatCardTateOfIsCyclic
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Theorems.hex_59.hex_e9.Thm_GroundTheory_Global_IdeleClassLimit_ideleClassMap_self_eq
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : IdeleClassGroup ℚ) :
    ideleClassEquiv ratRingEquiv c = ideleClassMap ℚ rationals.1 c := by
  have h := ideleClassEquiv_ideleClassMap_of_comm (L := ℚ) (L' := ℚ) (M := ℚ) (M' := rationals.1)
    (RingEquiv.refl ℚ) ratRingEquiv (fun l ↦ by
      rw [RingEquiv.refl_apply]
      exact (eq_ratCast (ratRingEquiv.toRingHom.comp (algebraMap ℚ ℚ)) l).trans
        (eq_ratCast (algebraMap ℚ rationals.1) l).symm) c
  rwa [ideleClassMap_self_eq, ideleClassEquiv_refl] at h
end GroundTheory.Global.IdeleClassLimit
