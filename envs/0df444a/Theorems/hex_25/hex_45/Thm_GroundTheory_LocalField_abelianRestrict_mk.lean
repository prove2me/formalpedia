-- Prove2me | Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
-- name    : GroundTheory.LocalField.abelianRestrict_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:54.148158+00:00
-- url     : https://prove2.me/theorems/25452830-c838-5bbd-bdf0-0a3bfd90f5b4
-- title:
--   Local Field: abelian Restrict mk
-- statement:
--   The Local Field construction uses the abelian Restrict mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L106-L108

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
variable [IsMulCommutative (L ≃ₐ[K] L)]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.abelianRestrict_mk (σ : Ω ≃ₐ[K] Ω) :
    abelianRestrict L (σ : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) = σ.restrictNormal L := by sorry

attribute [defeq] GroundTheory.LocalField.abelianRestrict_mk
