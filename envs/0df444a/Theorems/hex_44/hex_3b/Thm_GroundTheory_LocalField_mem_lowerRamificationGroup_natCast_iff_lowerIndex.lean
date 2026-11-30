-- Prove2me | Theorems.hex_44.hex_3b.Thm_GroundTheory_LocalField_mem_lowerRamificationGroup_natCast_iff_lowerIndex
-- name    : GroundTheory.LocalField.mem_lowerRamificationGroup_natCast_iff_lowerIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T06:17:36.7298+00:00
-- url     : https://prove2.me/theorems/443b8e36-eb6e-5c6a-82ae-40bb89cf00f0
-- title:
--   Local Field: mem lower Ramification Group nat Cast iff lower Index
-- statement:
--   The Local Field construction uses the mem lower Ramification Group nat Cast iff lower Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LowerIndex.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LowerIndex.lean#L48-L51

import Mathlib
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_0f.hex_cb.Def_GroundTheory_LocalFields_LowerIndex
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
open ValuativeRel IsLocalRing IsDiscreteValuationRing Polynomial
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {K L}

theorem GroundTheory.LocalField.mem_lowerRamificationGroup_natCast_iff_lowerIndex {n : ℕ} {σ : L ≃ₐ[K] L} :
    σ ∈ lowerRamificationGroup K L n ↔ ((n + 1 : ℕ) : ℕ∞) ≤ lowerIndex K L σ := by sorry
