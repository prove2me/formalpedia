-- Prove2me | solution 1 for UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.isUnit_logTeich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:40.676879+00:00
-- url     : https://prove2.me/submissions/e6052d6b-8ae2-461f-a9b8-4622dadc470f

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
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_14.hex_a1.Thm_Reformulated_AutPerF_Bcris_isUnit_logTeich
import Theorems.hex_cb.hex_a0.Thm_Reformulated_AutPerF_Bcris_isUnit_p
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow
import Theorems.hex_cc.hex_53.Thm_Reformulated_AutPerF_IsPrimitive_padicPow_iff
import Theorems.hex_63.hex_4e.Thm_Reformulated_AutPerF_isPrimitive_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootAlt
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open UnitOfRootAlt.Bridge UnitOfRootAlt.Bridge.CrisLoc UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
theorem _root_.solution [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
    (η : tateModule p R) (h : η ≠ 1) : IsUnit (Bcris.logTeich η) := by
  obtain ⟨a, rfl⟩ := (isPrimitive_eps p R).padicPow_surjective η
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (tateModule.padicPow_zero _)
  rw [PadicInt.unitCoeff_spec ha, tateModule.padicPow_mul, ← Nat.cast_pow,
    tateModule.padicPow_natCast, Bcris.logTeich_pow, Nat.cast_pow]
  exact (Bcris.isUnit_p.pow _).mul
    (Bcris.isUnit_logTeich (((isPrimitive_eps p R).padicPow_iff _).2 (Units.isUnit _)))
end UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
