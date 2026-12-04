-- Prove2me | solution 1 for GlobalTheory.T.rational_units_haar_character_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:29.187577+00:00
-- url     : https://prove2.me/submissions/edcb2b35-e0e1-4e7e-b4d8-883c211da6db

import Mathlib
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Theorems.hex_1b.hex_d4.Thm_GlobalTheory_CompanionTheory_AdeleModule_distribHaarChar_principal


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (a : Fˣ), distribHaarChar (AdeleRing (𝓞 F) F) (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) a) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal | exact GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal | (intros; apply GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal <;> assumption)
end _root_.GlobalTheory.T
