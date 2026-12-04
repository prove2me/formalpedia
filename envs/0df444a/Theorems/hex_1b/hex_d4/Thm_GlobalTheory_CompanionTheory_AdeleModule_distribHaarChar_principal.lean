-- Prove2me | Theorems.hex_1b.hex_d4.Thm_GlobalTheory_CompanionTheory_AdeleModule_distribHaarChar_principal
-- name    : GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:21:48.68838+00:00
-- url     : https://prove2.me/theorems/1bd49c22-5bec-437a-ae59-eb7b0dd11b16
-- title:
--   Adele Module: distrib Haar Char principal
-- statement:
--   The Adele Module construction uses the distrib Haar Char principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaHeisenbergTranslatesSeparate.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaHeisenbergTranslatesSeparate.lean#L10-L28

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleModule

theorem GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal : ∀ (F : Type) [Field F] [NumberField F]
    [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (a : Fˣ),
    distribHaarChar (AdeleRing (𝓞 F) F)
      (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) a) = 1 := by sorry
