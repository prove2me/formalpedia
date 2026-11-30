-- Prove2me | Theorems.hex_1c.hex_fa.Thm_GroundTheory_LocalField_baseChangeArtinMap_apply
-- name    : GroundTheory.LocalField.baseChangeArtinMap_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:46.378334+00:00
-- url     : https://prove2.me/theorems/1cfa14aa-b183-5b05-b3cc-23f031dfc7a5
-- title:
--   Local Field: base Change Artin Map apply
-- statement:
--   The Local Field construction uses the base Change Artin Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L170-L187

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.LocalField.baseChangeArtinMap_apply (x : Eˣ)
    (g : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)))
    (hg : (QuotientGroup.mk g : TopologicalAbelianization _) =
      (localClassFieldData K Ω).reciprocityLimit
      (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) ((unitsEquivFixingOpen K E).symm x))
    (y : maximalAbelianExtension E Ω) :
    ((baseChangeArtinMap K E x y : maximalAbelianExtension E Ω) : Ω) = (g : Ω ≃ₐ[K] Ω) y := by sorry
