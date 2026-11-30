-- Prove2me | Theorems.hex_13.hex_1f.Thm_Reformulated_AutPerF_tateModule_map_eq_padicPow
-- name    : Reformulated.AutPerF.tateModule.map_eq_padicPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:51:15.296448+00:00
-- url     : https://prove2.me/theorems/131f826d-959a-4fee-b126-0b71337863d9
-- title:
--   tate Module: map eq padic Pow
-- statement:
--   The tate Module construction uses the map eq padic Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L142-L144

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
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
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
variable {p R}

theorem Reformulated.AutPerF.tateModule.map_eq_padicPow (e : R ≃+* R) (η : tateModule p R) :
    tateModule.map p (e : R →+* R) η = padicPow η (cyclotomicCharacter R p e) := by sorry
