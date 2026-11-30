-- Prove2me | Theorems.hex_0f.hex_5c.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_log_change
-- name    : PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.log_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:46:13.378627+00:00
-- url     : https://prove2.me/theorems/0f5c8c52-914d-5e27-88f0-e38a4886285e
-- title:
--   Pow Mul Eq Zero Lemmas: log change
-- statement:
--   The Pow Mul Eq Zero Lemmas construction uses the log change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L217-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L217-L226

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowMulEqZero
open Ideal Reformulated.AutPerF
open scoped Nat
open PowMulEqZero.Bridge PowMulEqZero.Bridge.CrisLoc PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.log_change [IsDomain R] (e : tateModule p R) {ε : tateModule p R} (hε : IsPrimitive ε)
    {z : Acris p R} (hz : Acris.logTeich ε * z = 0) : Acris.logTeich e * z = 0 := by sorry
