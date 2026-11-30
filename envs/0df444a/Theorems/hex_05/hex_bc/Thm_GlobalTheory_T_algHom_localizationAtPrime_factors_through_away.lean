-- Prove2me | Theorems.hex_05.hex_bc.Thm_GlobalTheory_T_algHom_localizationAtPrime_factors_through_away
-- name    : GlobalTheory.T.algHom_localizationAtPrime_factors_through_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:03.55983+00:00
-- url     : https://prove2.me/theorems/05bc7b11-c543-55c0-b6a5-ae9cc3947d12
-- title:
--   T: alg Hom localization At Prime factors through away
-- statement:
--   The T construction uses the alg Hom localization At Prime factors through away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLocalizationAtPrimeFactorsThroughAwayStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLocalizationAtPrimeFactorsThroughAwayStatement.lean#L5-L6

import Mathlib
import Definitions.hex_72.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAway
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algHom_localizationAtPrime_factors_through_away : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra.FinitePresentation R A] (p : Ideal B) [p.IsPrime] (φ : A →ₐ[R] Localization.AtPrime p), ∃ (g : B) (hg : g ∉ p) (ψ : A →ₐ[R] Localization.Away g), ∀ a, Localization.awayLift (algebraMap B (Localization.AtPrime p)) g (IsLocalization.map_units (Localization.AtPrime p) (⟨g, hg⟩ : p.primeCompl)) (ψ a) = φ a := by sorry
