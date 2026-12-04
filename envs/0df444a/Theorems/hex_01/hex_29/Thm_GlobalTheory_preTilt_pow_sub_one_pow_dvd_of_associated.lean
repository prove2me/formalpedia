-- Prove2me | Theorems.hex_01.hex_29.Thm_GlobalTheory_preTilt_pow_sub_one_pow_dvd_of_associated
-- name    : GlobalTheory.preTilt_pow_sub_one_pow_dvd_of_associated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:01.692538+00:00
-- url     : https://prove2.me/theorems/0129e48c-1a3b-5c17-a464-55f466a4797e
-- title:
--   Global Theory: pre Tilt pow sub one pow dvd of associated
-- statement:
--   The Global Theory construction uses the pre Tilt pow sub one pow dvd of associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltUntiltDividesPow.lean#L37-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltUntiltDividesPow.lean#L37-L88

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_7b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
open GlobalTheory

theorem GlobalTheory.preTilt_pow_sub_one_pow_dvd_of_associated (p : ℕ) [hp : Fact p.Prime] (R : Type)
    [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (hreg : IsSMulRegular R (p : R)) (pflat f : PreTilt R p)
    (hpf : PreTilt.untilt pflat = (p : R))
    (hker : ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → pflat ∣ c)
    (hass : Associated ((PreTilt.untilt f - 1) ^ (p * (p - 1))) (p : R))
    (c : PreTilt R p) (hc : PreTilt.coeff 0 c = 0) : (f ^ p - 1) ^ (p - 1) ∣ c := by sorry
