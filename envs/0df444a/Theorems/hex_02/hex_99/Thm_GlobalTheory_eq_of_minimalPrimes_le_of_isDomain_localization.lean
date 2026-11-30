-- Prove2me | Theorems.hex_02.hex_99.Thm_GlobalTheory_eq_of_minimalPrimes_le_of_isDomain_localization
-- name    : GlobalTheory.eq_of_minimalPrimes_le_of_isDomain_localization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:14.197799+00:00
-- url     : https://prove2.me/theorems/0299830e-8781-42c3-936d-da35e77a2dd6
-- title:
--   Global Theory: eq of minimal Primes le of is Domain localization
-- statement:
--   The Global Theory construction uses the eq of minimal Primes le of is Domain localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L7-L24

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

theorem GlobalTheory.eq_of_minimalPrimes_le_of_isDomain_localization {A : Type} [CommRing A]
    (hA : ∀ (P : Ideal A) [P.IsPrime], IsDomain (Localization.AtPrime P))
    {P p q : Ideal A} [P.IsPrime] (hp : p ∈ minimalPrimes A) (hq : q ∈ minimalPrimes A)
    (hpP : p ≤ P) (hqP : q ≤ P) : p = q := by sorry
