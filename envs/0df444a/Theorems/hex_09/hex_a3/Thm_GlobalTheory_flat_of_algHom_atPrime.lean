-- Prove2me | Theorems.hex_09.hex_a3.Thm_GlobalTheory_flat_of_algHom_atPrime
-- name    : GlobalTheory.flat_of_algHom_atPrime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:21.740351+00:00
-- url     : https://prove2.me/theorems/09a34ae5-d052-4960-ab38-89fb0ea0e313
-- title:
--   Global Theory: flat of alg Hom at Prime
-- statement:
--   The Global Theory construction uses the flat of alg Hom at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebras.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebras.lean#L7-L29

import Mathlib
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAwayStatement
import Definitions.hex_af.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebras
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.flat_of_algHom_atPrime (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.Etale R A] [Algebra.Etale R B] (p : Ideal B) [p.IsPrime] (φ : A →ₐ[R] Localization.AtPrime p) :
    φ.toRingHom.Flat := by sorry
