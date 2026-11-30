-- Prove2me | Theorems.hex_25.hex_07.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_e7309b49bb65
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_e7309b49bb65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:30.115298+00:00
-- url     : https://prove2.me/theorems/2507b142-47d6-5159-a347-1228e74baa26
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists large prime dvd eval e7309b49bb65: P2 M Global Theory Companion Theory Hypotheses  Shintani exists large prime dvd eval e7309b49bb65
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists large prime dvd eval e7309b49bb65 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists large prime dvd eval e7309b49bb65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L13-L15

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_82.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_LargePrimeDivisors
import Definitions.hex_c1.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoiding
import Theorems.hex_1a.hex_4a.Thm_P2M_UpperTheory_Reformulated_B_P6_LargePrimeDivisors_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_8fd8b0229643

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_e7309b49bb65 (f : ℤ[X]) (hf : 0 < f.natDegree) (N : ℕ) :
    ∃ (p : ℕ) (m : ℤ), p.Prime ∧ N < p ∧ (p : ℤ) ∣ f.eval m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_large_prime_dvd_eval» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_large_prime_dvd_eval_e7309b49bb65
