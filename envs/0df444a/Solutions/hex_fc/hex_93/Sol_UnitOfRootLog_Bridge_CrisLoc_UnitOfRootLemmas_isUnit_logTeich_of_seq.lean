-- Prove2me | solution 1 for UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas.isUnit_logTeich_of_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:23:01.914716+00:00
-- url     : https://prove2.me/submissions/ca84d88c-7581-4f86-8210-684fc46e92ea

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_14.hex_a1.Thm_Reformulated_AutPerF_Bcris_isUnit_logTeich
import Theorems.hex_cb.hex_a0.Thm_Reformulated_AutPerF_Bcris_isUnit_p
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootLog
open Ideal Reformulated.AutPerF
open UnitOfRootLog.Bridge UnitOfRootLog.Bridge.CrisLoc UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
theorem _root_.solution (n : ℕ) (η : tateModule p R) (h : Tilt.seq n η.1 ≠ 1) :
    IsUnit (Bcris.logTeich η) := by
  induction n generalizing η with
  | zero => exact absurd (by rw [Tilt.seq_zero, tateModule.untilt_eq_one]) h
  | succ n ih =>
    by_cases h1 : Tilt.seq 1 η.1 = 1
    · let η' : tateModule p R := ⟨(frobeniusEquiv (Tilt p R) p).symm η.1, by
        change PreTilt.untilt _ = 1
        rw [← Tilt.seq_zero, Tilt.seq_frobeniusEquiv_symm]; exact h1⟩
      have h2 : η = η' ^ p := Subtype.ext (frobeniusEquiv_symm_pow_p (Tilt p R) p η.1).symm
      have h3 := ih η' (by
        change Tilt.seq n ((frobeniusEquiv (Tilt p R) p).symm η.1) ≠ 1
        rw [Tilt.seq_frobeniusEquiv_symm]; exact h)
      rw [h2, Bcris.logTeich_pow]
      exact Bcris.isUnit_p.mul h3
    · exact Bcris.isUnit_logTeich ((isPrimitive_iff η).2 h1)
end UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
