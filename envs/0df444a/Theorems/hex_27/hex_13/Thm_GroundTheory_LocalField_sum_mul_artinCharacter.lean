-- Prove2me | Theorems.hex_27.hex_13.Thm_GroundTheory_LocalField_sum_mul_artinCharacter
-- name    : GroundTheory.LocalField.sum_mul_artinCharacter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:50.521194+00:00
-- url     : https://prove2.me/theorems/2713a7a4-caa5-58b8-ba22-ed3c003f91db
-- title:
--   Local Field: sum mul artin Character
-- statement:
--   The Local Field construction uses the sum mul artin Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L99-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L99-L116

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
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
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.LocalField.sum_mul_artinCharacter (χ : (L ≃ₐ[K] L) → ℂ) :
    ∑ σ : L ≃ₐ[K] L, χ σ * (artinCharacter K L σ : ℂ) =
      residueDegree K L * ∑ σ : L ≃ₐ[K] L, ((lowerIndex K L σ).toNat : ℂ) * (χ 1 - χ σ) := by sorry
