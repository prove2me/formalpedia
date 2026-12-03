-- Prove2me | Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
-- name    : GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:38.638277+00:00
-- url     : https://prove2.me/theorems/202aaa45-061f-54c1-95e7-28f3dd97ab2a
-- title:
--   Local Field: fixing Subgroup Homeomorph apply
-- statement:
--   The Local Field construction uses the fixing Subgroup Homeomorph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L55-L58

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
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
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
variable [FiniteDimensional K E]
variable [IsGalois K Ω]

theorem GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
    (σ : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) (x : Ω) :
    fixingSubgroupHomeomorph E σ x = (σ : Ω ≃ₐ[K] Ω) x := by sorry

attribute [defeq] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
