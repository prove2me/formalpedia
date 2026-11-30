-- Prove2me | Theorems.hex_0e.hex_b1.Thm_Reformulated_AutPerF_Acris_map_logTeich_eq_smul
-- name    : Reformulated.AutPerF.Acris.map_logTeich_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:10:15.361001+00:00
-- url     : https://prove2.me/theorems/0eb1600d-9d7b-4749-9556-d9ea44cc3a98
-- title:
--   Acris: map log Teich eq smul
-- statement:
--   The Acris construction uses the map log Teich eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L146-L149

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

theorem Reformulated.AutPerF.Acris.map_logTeich_eq_smul (e : R ≃+* R) (η : tateModule p R) :
    Acris.map p (e : R →+* R) (Acris.logTeich η) =
      (cyclotomicCharacter R p e : ℤ_[p]) • Acris.logTeich η := by sorry
