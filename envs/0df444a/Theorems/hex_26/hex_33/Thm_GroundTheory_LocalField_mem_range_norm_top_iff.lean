-- Prove2me | Theorems.hex_26.hex_33.Thm_GroundTheory_LocalField_mem_range_norm_top_iff
-- name    : GroundTheory.LocalField.mem_range_norm_top_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:26.188478+00:00
-- url     : https://prove2.me/theorems/263328bb-fc71-514d-a0e3-9870874e5299
-- title:
--   Local Field: mem range norm top iff
-- statement:
--   The Local Field construction uses the mem range norm top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L163-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L163-L177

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
omit [IsSepClosure K Ω]

theorem GroundTheory.LocalField.mem_range_norm_top_iff (L : IntermediateField K Ω) [IsGalois K Ω] [FiniteDimensional K L]
    (a : fixedModule Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    a ∈ (norm Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))
        (fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω))).range ↔
      baseUnitsEquiv a ∈ (normUnits K L).range := by sorry
