-- Prove2me | solution 1 for UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.dvd_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:36.724609+00:00
-- url     : https://prove2.me/submissions/184af609-29e7-4bdf-99ce-5aab18682fce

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
import Theorems.hex_73.hex_f6.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_succ_mul_term
import Theorems.hex_12.hex_30.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_dvd_tail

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
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    algebraMap (Acris p R) (Bcris p R) (algebraMap (Ainf p R) (Acris p R) (u - 1)) ∣
      algebraMap (Acris p R) (Bcris p R) (Acris.log u hu) := by
  obtain ⟨N, hN⟩ := dvd_tail u hu
  have h := map_dvd (algebraMap (Acris p R) (Bcris p R)) hN
  rw [map_sub _ (Acris.log u hu)] at h
  rw [← sub_add_cancel (algebraMap (Acris p R) (Bcris p R) (Acris.log u hu))
    (algebraMap (Acris p R) (Bcris p R) (∑ k ∈ Finset.range N, (-1) ^ k * term u hu k))]
  refine dvd_add h ?_
  rw [map_sum]
  refine Finset.dvd_sum fun k _ => ?_
  rw [map_mul]
  refine Dvd.dvd.mul_left ?_ _
  have hk : IsUnit ((k + 1 : ℕ) : Bcris p R) := by
    rw [← map_natCast (algebraMap ℚ_[p] (Bcris p R))]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 k.succ_ne_zero)).map _
  rw [← hk.dvd_mul_left, ← map_natCast (algebraMap (Acris p R) (Bcris p R)), ← map_mul,
    succ_mul_term, map_pow]
  exact dvd_pow_self _ k.succ_ne_zero
end UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
