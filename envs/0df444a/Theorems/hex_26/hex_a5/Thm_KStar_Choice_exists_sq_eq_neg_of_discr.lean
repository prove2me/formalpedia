-- Prove2me | Theorems.hex_26.hex_a5.Thm_KStar_Choice_exists_sq_eq_neg_of_discr
-- name    : KStar.Choice.exists_sq_eq_neg_of_discr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:23:20.472435+00:00
-- url     : https://prove2.me/theorems/26a5a9f4-3a60-538b-ac1f-ae375f8098e4
-- title:
--   Choice: exists sq eq neg of discr
-- statement:
--   The Choice construction uses the exists sq eq neg of discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/ExistsSqEqNegOfDiscr.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/ExistsSqEqNegOfDiscr.lean#L96-L98

import Definitions.hex_ac.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCInhab
import Definitions.hex_39.hex_04.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_ExistsAvoidProgression
import Mathlib
import Definitions.hex_37.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostPrimes
import Definitions.hex_52.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsIsPrimitiveRootIff
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_HeckeCharacterLocalChoice
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
import Definitions.hex_22.hex_40.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HvQuadInertia
import Definitions.hex_2b.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_ExistsSqEqNegOfDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.Choice
open KStar.IdealValuations
open KStar.Ram DirichletCharacter

theorem KStar.Choice.exists_sq_eq_neg_of_discr {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {d : ℕ} (hd : d ≠ 0) (hKd : discr K = -(d : ℤ)) :
    (∃ δ : K, δ ^ 2 = -(d : K)) ∧ IsTotallyComplex K := by sorry
