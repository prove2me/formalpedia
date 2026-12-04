-- Prove2me | Theorems.hex_2f.hex_18.Thm_UpperTheory_tameInertiaCharacter_frobenius_conj_eq_pow
-- name    : UpperTheory.tameInertiaCharacter_frobenius_conj_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:43.192477+00:00
-- url     : https://prove2.me/theorems/2f18710a-31f4-5df1-840c-f154c2176378
-- title:
--   Upper Theory: tame Inertia Character frobenius conj eq pow
-- statement:
--   The Upper Theory construction uses the tame Inertia Character frobenius conj eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/TameInertiaCharacterFrobeniusConjEqPow.lean#L111-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/TameInertiaCharacterFrobeniusConjEqPow.lean#L111-L177

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_8e.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_IsSemisimpleInducedParam
import Definitions.hex_61.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_WDBasic
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_c0.hex_1b.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAddCharInvariantIffFiniteFieldAutEqOne
import Definitions.hex_e3.hex_ae.Def_Development_AutomorphicArithmetic_WhittakerHecke_TameInertiaCharacterFrobeniusConjEqPow
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
open UpperTheory.IrreducibleNonTameWeilDeligne Multiplicative

theorem UpperTheory.tameInertiaCharacter_frobenius_conj_eq_pow :
    ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
        {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) (n : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [Finite K] (f : RingAut K)
        (π : Ine (F := E) A →* Multiplicative K), Nat.card K = normV w ^ n → orderOf f = n → Function.Surjective π →
        IsOpen (π.ker : Set (Ine (F := E) A)) →
        (∀ t t' : Ine (F := E) A, ineIncl h t' = frob h * ineIncl h t * (frob h)⁻¹ →
          π t' = Multiplicative.ofAdd (f (Multiplicative.toAdd (π t)))) →
        ∃ J : WD h, IsIrrWD J ∧ J.lpDim = n ∧ (∀ σ, ‖(J.eig σ).prod‖ = 1) ∧
          ∀ (V : WD h) ξ hξ, IsTameWD V → J ≠ V.lpTwist ξ hξ := by sorry
