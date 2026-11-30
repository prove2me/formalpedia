-- Prove2me | Theorems.hex_07.hex_4f.Thm_Reformulated_AutPerF_Acris_theta_surjective
-- name    : Reformulated.AutPerF.Acris.theta_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:30.447937+00:00
-- url     : https://prove2.me/theorems/074f7356-62e3-42a8-a970-2014c8d92216
-- title:
--   Acris: theta surjective
-- statement:
--   The Acris construction uses the theta surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L233-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L233-L236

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

theorem Reformulated.AutPerF.Acris.theta_surjective (hθ : Function.Surjective (Ainf.theta p R)) :
    Function.Surjective (theta p R) := by sorry
