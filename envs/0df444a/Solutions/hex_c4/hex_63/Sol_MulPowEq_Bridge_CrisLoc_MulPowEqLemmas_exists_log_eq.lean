-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.exists_log_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:03:43.927574+00:00
-- url     : https://prove2.me/submissions/f7366445-26a7-4723-ad51-72e251637b5f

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
import Theorems.hex_37.hex_46.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_isUnit_of_sub_one_mem
import Theorems.hex_8a.hex_05.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_limit
import Theorems.hex_8c.hex_71.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_geom_sum_eq
import Theorems.hex_86.hex_54.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_mem_jac
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
import Theorems.hex_59.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_eq_zero_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MulPowEq
open Ideal Reformulated.AutPerF
open scoped Nat
open MulPowEq.Bridge MulPowEq.Bridge.CrisLoc MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ l d : Acris p R, IsUnit d ∧
      (p : Acris p R) ^ 2 * l = algebraMap (Ainf p R) (Acris p R) u ^ p ^ 2 - 1 ∧
      Acris.log u hu = l * d := by
  set U := algebraMap (Ainf p R) (Acris p R) u with hU
  have h0 : ∀ n, ∃ l : Acris p R, (p : Acris p R) ^ n * l = U ^ p ^ n - 1 ∧
      (p : Acris p R) ^ n ∣ Acris.log u hu - l := by
    intro n
    obtain ⟨l, hl, hl'⟩ := Acris.exists_quot u hu n
    refine ⟨algebraMap _ _ l, ?_, ?_⟩
    · have := congrArg (algebraMap (AcrisZero p R) (Acris p R)) hl
      rwa [map_mul, map_pow, map_natCast, map_sub, map_one, map_pow,
        ← IsScalarTower.algebraMap_apply] at this
    · rw [← Acris.eval_eq_zero_iff, map_sub, hl', Acris.eval_algebraMap, sub_self]
  choose l hl hl' using h0
  have h1 : ∀ n, ∃ c, l (n + 3) = l (n + 2) * (1 + (p : Acris p R) ^ (n + 1) * c) := by
    intro n
    obtain ⟨g, hg⟩ := geom_sum_eq p (U ^ p ^ (n + 2))
    refine ⟨l (n + 2) * g, Acris.p_pow_mul_cancel (n + 3) ?_⟩
    have h2 := mul_geom_sum (U ^ p ^ (n + 2)) p
    rw [hg, ← pow_mul, ← pow_succ, ← hl, ← hl] at h2
    rw [← h2]
    ring
  choose c hc using h1
  let d : ℕ → Acris p R := fun n => ∏ i ∈ Finset.range n, (1 + (p : Acris p R) ^ (i + 1) * c i)
  have hd : ∀ n, d (n + 1) = d n * (1 + (p : Acris p R) ^ (n + 1) * c n) := fun n =>
    Finset.prod_range_succ _ _
  have hld : ∀ n, l (n + 2) = l 2 * d n := by
    intro n
    induction n with
    | zero => simp [d]
    | succ n ih => rw [hd, ← mul_assoc, ← ih]; exact hc n
  obtain ⟨D, hD⟩ := exists_limit (p : Acris p R) d fun n =>
    ⟨d n * p * c n, by rw [hd]; ring⟩
  refine ⟨l 2, D, isUnit_of_sub_one_mem ?_, hl 2, ?_⟩
  · obtain ⟨z, hz⟩ := hD 1
    have : D - 1 = p * (c 0 - z) := by
      have h3 : d 1 = 1 + p * c 0 := by simp [d]
      rw [h3] at hz
      linear_combination -hz
    rw [this]
    exact mul_mem_right _ _ p_mem_jac
  · rw [← sub_eq_zero]
    refine Acris.eq_zero_of_forall_dvd fun n => ?_
    have : Acris.log u hu - l 2 * D = (Acris.log u hu - l (n + 2)) + l 2 * (d n - D) := by
      rw [hld n]; ring
    rw [this]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans (hl' (n + 2))) ((hD n).mul_left _)
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
