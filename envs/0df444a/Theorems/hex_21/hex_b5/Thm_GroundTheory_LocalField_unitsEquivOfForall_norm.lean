-- Prove2me | Theorems.hex_21.hex_b5.Thm_GroundTheory_LocalField_unitsEquivOfForall_norm
-- name    : GroundTheory.LocalField.unitsEquivOfForall_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:57.237044+00:00
-- url     : https://prove2.me/theorems/21b50c1c-558d-49a1-8dfb-e37f759f2333
-- title:
--   Local Field: units Equiv Of Forall norm
-- statement:
--   The Local Field construction uses the units Equiv Of Forall norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiomDictionary.lean#L467-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiomDictionary.lean#L467-L475

import Mathlib
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_78.hex_96.Def_GroundTheory_LocalFields_LocalAxiomTransport
import Definitions.hex_b1.hex_3e.Def_GroundTheory_LocalFields_LocalAxiomDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable (K' L' : Subgroup (Ω ≃ₐ[K] Ω)) {E F : IntermediateField K Ω} (hEF : E ≤ F)
  (hK : E.fixingSubgroup = K') (hL : F.fixingSubgroup = L')

theorem GroundTheory.LocalField.unitsEquivOfForall_norm [FiniteDimensional K F] [(L'.subgroupOf K').FiniteIndex]
    (a : fixedModule Ωˣ L') :
    unitsEquivOfForall K' E (mem_iff_forall_of_fixingSubgroup_eq K' hK) (norm Ωˣ K' L' a) =
      normUnits E (extendScalars hEF)
        (unitsEquivOfForall L' (extendScalars hEF) (mem_extendScalars_iff_forall L' hEF hL) a) := by sorry
