-- Prove2me | Theorems.hex_36.hex_58.Thm_GlobalTheory_CompanionTheory_UnrCM_algebraMap_int_ringOfIntegers_surjective
-- name    : GlobalTheory.CompanionTheory.UnrCM.algebraMap_int_ringOfIntegers_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:38:17.441359+00:00
-- url     : https://prove2.me/theorems/36589e58-81f7-512b-8ab4-67371289a2cc
-- title:
--   Unr CM: algebra Map int ring Of Integers surjective
-- statement:
--   The Unr CM construction uses the algebra Map int ring Of Integers surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L8-L16

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrCM

theorem GlobalTheory.CompanionTheory.UnrCM.algebraMap_int_ringOfIntegers_surjective (F : Type) [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) : Function.Surjective (algebraMap ℤ (𝓞 F)) := by sorry
