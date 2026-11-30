-- Prove2me | solution 1 for P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:49.331994+00:00
-- url     : https://prove2.me/submissions/77fbf94d-4ac5-4709-b7ea-1588648a145d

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
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_08.hex_af.Thm_Reformulated_AutPerF_Bcris_logTeich_mul
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow
import Theorems.hex_56.hex_38.Thm_Reformulated_AutPerF_tateModule_exists_padicPow_eq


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
theorem _root_.solution (η : tateModule p R) (a : ℤ_[p]) :
    Acris.logTeich η ∣ Acris.logTeich (tateModule.padicPow η a) := by
  refine ⟨algebraMap ℤ_[p] (Acris p R) a, sub_eq_zero.1 (Acris.eq_zero_of_forall_dvd fun k => ?_)⟩
  have h := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k a)
  obtain ⟨η', hη'⟩ := tateModule.exists_padicPow_eq η h
  have h2 := map_dvd (algebraMap ℤ_[p] (Acris p R)) h
  rw [map_pow, map_natCast, map_sub, map_natCast] at h2
  obtain ⟨b, hb⟩ := h2
  rw [hη', Acris.logTeich_mul, Acris.logTeich_pow, Acris.logTeich_pow, eq_add_of_sub_eq hb,
    Nat.cast_pow]
  exact ⟨Acris.logTeich η' - Acris.logTeich η * b, by ring⟩
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
