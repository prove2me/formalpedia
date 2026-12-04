-- Prove2me | solution 1 for GlobalTheory.T.tilt_untilt_divides_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:53:26.387501+00:00
-- url     : https://prove2.me/submissions/517869a3-1294-4204-bfdd-245d5ce3c845

import Mathlib
import Definitions.hex_7b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPow
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
import Theorems.hex_01.hex_29.Thm_GlobalTheory_preTilt_pow_sub_one_pow_dvd_of_associated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) → ∀ (pflat f : PreTilt R p), PreTilt.untilt pflat = (p : R) → (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → pflat ∣ c) → Associated ((PreTilt.untilt f - 1) ^ (p * (p - 1))) (p : R) → ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → (f ^ p - 1) ^ (p - 1) ∣ c := by
  first | exact @GlobalTheory.preTilt_pow_sub_one_pow_dvd_of_associated | exact GlobalTheory.preTilt_pow_sub_one_pow_dvd_of_associated | (intros; apply GlobalTheory.preTilt_pow_sub_one_pow_dvd_of_associated <;> assumption)
end _root_.GlobalTheory.T
