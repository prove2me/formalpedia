-- Prove2me | solution 1 for CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:01:36.327699+00:00
-- url     : https://prove2.me/submissions/c35fbf31-ec9b-405a-b1a4-4424f983edd0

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
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
open CrisExtensionUnit
universe u
open CrisExtensionUnit.Bridge CrisExtensionUnit.Bridge.CrisLoc CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
open Ideal Reformulated.AutPerF
namespace CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
theorem _root_.solution {A : Type*} [CommRing A] (p : ℕ) [IsAdicComplete (span {(p : A)}) A] (v r t : A)
    (h0 : v ^ p - 1 = p * ((v - 1) * r)) (hr : r - 1 ∈ jacobson (⊥ : Ideal A))
    (hv : v - 1 ∈ jacobson (⊥ : Ideal A))
    (ht : ∀ (n : ℕ) (w : A), v ^ p ^ n - 1 = (p : A) ^ n * w → (p : A) ^ n ∣ t - w) :
    ∃ L : A, IsUnit L ∧ t = (v - 1) * L := by
  choose z hz using fun n w h => step p n v w h
  let f : (n : ℕ) → {w : A // v ^ p ^ (n + 1) - 1 = (p : A) ^ (n + 1) * ((v - 1) * w)} :=
    fun n => Nat.rec ⟨r, by simpa using h0⟩
      (fun n w => ⟨w.1 + (p : A) ^ n * ((v - 1) * z n w.1 w.2), hz n w.1 w.2⟩) n
  have hf0 : (f 0).1 = r := rfl
  have hf : ∀ n, (f (n + 1)).1 = (f n).1 + (p : A) ^ n * ((v - 1) * z n (f n).1 (f n).2) :=
    fun n => rfl
  have hmem : ∀ (n : ℕ) (x : A),
      x ∈ (span {(p : A)} ^ n • ⊤ : Submodule A A) ↔ (p : A) ^ n ∣ x := fun n x => by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := span {(p : A)}) (M := A) inferInstance
    (f := fun n => (f n).1) (by
      intro m n hle
      rw [SModEq.sub_mem, hmem]
      induction n, hle using Nat.le_induction with
      | base => simp
      | succ n hle ih =>
        rw [hf, ← sub_sub]
        exact dvd_sub ih ((pow_dvd_pow _ hle).mul_right _))
  simp only [SModEq.sub_mem, hmem] at hL
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hL 1
    have hp : (p : A) ∈ jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot (span {(p : A)}) (mem_span_singleton_self _)
    have hL1 : L - 1 ∈ jacobson (⊥ : Ideal A) := by
      have : L - 1 = (r - 1) + (v - 1) * z 0 (f 0).1 (f 0).2 - p * y := by
        have h1 : (f 1).1 = (f 0).1 + (p : A) ^ 0 * ((v - 1) * z 0 (f 0).1 (f 0).2) := hf 0
        linear_combination hf0 - hy + h1
      rw [this]
      exact sub_mem (add_mem hr (mul_mem_right _ _ hv)) (mul_mem_right _ _ hp)
    simpa using Ideal.mem_jacobson_bot.1 hL1 1
  · rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := span {(p : A)}) inferInstance _ fun n => ?_
    rw [SModEq.zero, hmem]
    have h1 := (pow_dvd_pow _ n.le_succ).trans (ht (n + 1) _ (f n).2)
    have h2 := (hL n).mul_left (v - 1)
    convert dvd_add h1 h2 using 1
    ring
end CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
