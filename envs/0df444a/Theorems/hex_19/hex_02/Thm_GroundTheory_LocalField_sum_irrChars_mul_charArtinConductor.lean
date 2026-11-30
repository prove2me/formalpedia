-- Prove2me | Theorems.hex_19.hex_02.Thm_GroundTheory_LocalField_sum_irrChars_mul_charArtinConductor
-- name    : GroundTheory.LocalField.sum_irrChars_mul_charArtinConductor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:32:52.069307+00:00
-- url     : https://prove2.me/theorems/19020c14-8756-5756-9c68-766bcb81b7bb
-- title:
--   Local Field: sum irr Chars mul char Artin Conductor
-- statement:
--   The Local Field construction uses the sum irr Chars mul char Artin Conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean#L32-L40

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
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
variable [IsGalois K L]

theorem GroundTheory.LocalField.sum_irrChars_mul_charArtinConductor :
    ∑ χ ∈ irrChars (L ≃ₐ[K] L), χ 1 * charArtinConductor K L χ =
      ((residueDegree K L * differentExponent K L : ℕ) : ℂ) := by sorry
