-- Prove2me | Theorems.hex_03.hex_d8.Thm_Reformulated_AutPerF_Acris_factorial_mul_dpow
-- name    : Reformulated.AutPerF.Acris.factorial_mul_dpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:48:29.656751+00:00
-- url     : https://prove2.me/theorems/03d87b5c-c417-452d-a3b8-c989e5912e2b
-- title:
--   Acris: factorial mul dpow
-- statement:
--   The Acris construction uses the factorial mul dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L296-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L296-L298

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v w
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
variable [IsDomain R] [CharZero R] [IsDomain S] [CharZero S]
open Reformulated.AutPerF.Acris

theorem Reformulated.AutPerF.Acris.factorial_mul_dpow (hθ : Function.Surjective (Ainf.theta p R)) (n : ℕ) {x : Acris p R}
    (hx : theta p R x = 0) : (n ! : Acris p R) * (dividedPowers hθ).dpow n x = x ^ n := by sorry
