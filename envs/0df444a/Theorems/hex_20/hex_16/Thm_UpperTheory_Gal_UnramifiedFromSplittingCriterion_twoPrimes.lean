-- Prove2me | Theorems.hex_20.hex_16.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_twoPrimes
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.twoPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:46.932311+00:00
-- url     : https://prove2.me/theorems/201613f4-d07a-59a0-9495-c9bb30e9902d
-- title:
--   Unramified From Splitting Criterion: two Primes
-- statement:
--   The Unramified From Splitting Criterion construction uses the two Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/TwoPrimes.lean#L37-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/TwoPrimes.lean#L37-L89

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_a6.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjOfSq
import Definitions.hex_2e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_TwoPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
open UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.twoPrimes :
    PrimeWith → TwoPrimes := by sorry
