-- Prove2me | solution 1 for CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas.exists_pow_eq_p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:56.29088+00:00
-- url     : https://prove2.me/submissions/51930a0c-580f-4990-b04c-1a1ea257d02b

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
import Theorems.hex_ff.hex_84.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_gamma_pow
import Theorems.hex_ff.hex_94.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_pow
import Theorems.hex_86.hex_54.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_mem_jac
import Theorems.hex_4c.hex_5e.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_mem_jac_of_pow
import Theorems.hex_2e.hex_69.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_p_mem_jac
import Theorems.hex_bb.hex_0d.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_p_dvd_gamma_pow
import Theorems.hex_88.hex_d0.Thm_Reformulated_AutPerF_AcrisZero_factorial_mul_gamma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtension
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisExtension.Bridge CrisExtension.Bridge.CrisLoc CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
theorem _root_.solution (x : Ainf p R) (hx : Ainf.theta p R x = 0) :
    ∃ z ∈ jacobson (⊥ : Ideal (Acris p R)), algebraMap (Ainf p R) (Acris p R) x ^ p = p * z := by
  have hp : p.Prime := Fact.out
  refine ⟨((p - 1)! : ℕ) * algebraMap (AcrisZero p R) _ (AcrisZero.gamma p x hx), ?_, ?_⟩
  · refine Ideal.mul_mem_left _ _ (mem_jac_of_pow (n := p) ?_)
    obtain ⟨c, hc⟩ := p_dvd_gamma_pow x hx
    rw [← map_pow, hc, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ p_mem_jac
  · have h := congrArg (algebraMap (AcrisZero p R) (Acris p R))
      (AcrisZero.factorial_mul_gamma p x hx)
    rw [map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at h
    rw [← h, ← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred hp.ne_zero]
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
