-- Prove2me | Theorems.hex_0f.hex_21.Thm_GlobalTheory_isOpen_zeroLocus_of_mem_minimalPrimes
-- name    : GlobalTheory.isOpen_zeroLocus_of_mem_minimalPrimes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:40.909997+00:00
-- url     : https://prove2.me/theorems/0f21c6ab-9f99-51dd-96a5-a3e6569adbcf
-- title:
--   Global Theory: is Open zero Locus of mem minimal Primes
-- statement:
--   The Global Theory construction uses the is Open zero Locus of mem minimal Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L26-L44

import Mathlib
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_22.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecOfQuasiFiniteOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.isOpen_zeroLocus_of_mem_minimalPrimes {A : Type} [CommRing A] [IsNoetherianRing A]
    (hA : ∀ (P : Ideal A) [P.IsPrime], IsDomain (Localization.AtPrime P))
    {p : Ideal A} (hp : p ∈ minimalPrimes A) : IsOpen (PrimeSpectrum.zeroLocus (p : Set A)) := by sorry
