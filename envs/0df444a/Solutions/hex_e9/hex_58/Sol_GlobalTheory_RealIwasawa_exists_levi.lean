-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:36.439914+00:00
-- url     : https://prove2.me/submissions/42330dae-64fe-4daa-b6db-c287d8e5f727

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {A : Type*} [Ring A]
variable [StarRing A]
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (J T p q α β : A) (hJ : star J = J) (hJJ : J * J = 1) (hT : star T = T) (hTT : T * T = T)
    (hiso : T * J * T = 0) (hp : star p * J * p = J) (hpq : p * q = 1) (hpT : T * p * T = p * T)
    (hqT : T * q * T = q * T) (hβα : β * α = T) (h1 : T * α = α) (h2 : α * T = α) (h3 : T * β = β)
    (h4 : β * T = β) :
    ∃ m : A, star m * J * m = J ∧ m * T = α ∧ star m * T = star α ∧ J * star m * J * T = β ∧
      T * ((p - m) * (J * star m * J) * (1 - J * T * J)) = (p - m) * (J * star m * J) * (1 - J * T * J) := by
  obtain ⟨R, hR⟩ : ∃ R, R = 1 - T - J * T * J := ⟨_, rfl⟩
  have JJ : ∀ x, J * (J * x) = x := fun x => by rw [← mul_assoc, hJJ, one_mul]
  have TT : ∀ x, T * (T * x) = T * x := fun x => by rw [← mul_assoc, hTT]
  have hiso' : T * (J * T) = 0 := by rw [← mul_assoc, hiso]
  have TJT : ∀ x, T * (J * (T * x)) = 0 := fun x => by rw [← mul_assoc, ← mul_assoc, hiso, zero_mul]
  have sR : star R = R := by simp [hR, hJ, hT, mul_assoc]
  have RT : R * T = 0 := by simp [hR, sub_mul, mul_assoc, hTT, hiso']
  have TR : T * R = 0 := by simp [hR, mul_sub, mul_assoc, hTT, TJT]
  have JR : J * R = R * J := by
    simp only [hR, mul_sub, sub_mul, mul_assoc, JJ, hJJ, one_mul, mul_one]; abel
  have RJT : R * (J * T) = 0 := by rw [← mul_assoc, ← JR, mul_assoc, RT, mul_zero]
  have TJR : T * (J * R) = 0 := by rw [JR, ← mul_assoc, TR, zero_mul]
  have RR : R * R = R := by
    conv_lhs => rw [show R * R = R * (1 - T - J * T * J) by rw [← hR]]
    rw [mul_sub, mul_sub, RT, ← mul_assoc, RJT]; simp
  have s1 : star α * T = star α := by rw [← hT, ← star_mul, h1]
  have s2 : T * star α = star α := by rw [← hT, ← star_mul, h2]
  have s3 : star β * T = star β := by rw [← hT, ← star_mul, h3]
  have s4 : T * star β = star β := by rw [← hT, ← star_mul, h4]
  have s5 : star α * star β = T := by rw [← star_mul, hβα, hT]
  have Jp : J * p = star q * J := by
    conv_rhs => rw [← hp, ← mul_assoc, ← mul_assoc, ← star_mul, hpq, star_one, one_mul]
  have Tq : T * star q = T * star q * T := by
    have := congrArg star hqT
    simp only [star_mul, hT] at this
    rw [mul_assoc, this]
  have TJpR : T * (J * (p * R)) = 0 := by
    rw [← mul_assoc J, Jp, mul_assoc, ← mul_assoc T, Tq, mul_assoc, TJR, mul_zero]
  have pR : p * R = T * (p * R) + R * (p * R) := by
    conv_rhs => rw [show R * (p * R) = (1 - T - J * T * J) * (p * R) by rw [← hR]]
    simp only [sub_mul, mul_assoc, TJpR]; simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R * (p * R) := ⟨_, rfl⟩
  have Rρ : R * ρ = ρ := by rw [hρ, ← mul_assoc, RR]
  have ρR : ρ * R = ρ := by rw [hρ, mul_assoc, mul_assoc, RR]
  have r1 : star ρ * R = star ρ := by rw [← sR, ← star_mul, Rρ]
  have r2 : R * star ρ = star ρ := by rw [← sR, ← star_mul, ρR]
  have ρT : ρ * T = 0 := by rw [← ρR, mul_assoc, RT, mul_zero]
  have ρT' : star ρ * T = 0 := by rw [← r1, mul_assoc, RT, mul_zero]
  have ρJT' : star ρ * (J * T) = 0 := by rw [← r1, mul_assoc, RJT, mul_zero]
  have Tρ : T * ρ = 0 := by rw [← Rρ, ← mul_assoc, TR, zero_mul]
  have TJρ : T * (J * ρ) = 0 := by rw [← Rρ, ← mul_assoc J, ← mul_assoc, TJR, zero_mul]
  have ρJρ : star ρ * (J * ρ) = R * J := by
    have e : star (p * R) * J * (p * R) = R * J := by
      rw [star_mul, sR, mul_assoc, mul_assoc, ← mul_assoc J, ← mul_assoc (star p), ← mul_assoc (star p), hp, JR,
        ← mul_assoc, RR]
    rw [← hρ] at pR
    rw [pR, star_add, star_mul, hT] at e
    have z : ∀ x, star ρ * (J * (T * x)) = 0 := fun x => by
      rw [← mul_assoc J, ← mul_assoc, ρJT', zero_mul]
    simpa only [add_mul, mul_add, mul_assoc, TJT, TJρ, z, mul_zero, zero_add] using e
  have βJT : star β * (J * T) = 0 := by rw [← s3, mul_assoc, hiso', mul_zero]
  have βJT' : β * (J * T) = 0 := by rw [← h4, mul_assoc, hiso', mul_zero]
  have αJT : star α * (J * T) = 0 := by rw [← s1, mul_assoc, hiso', mul_zero]
  obtain ⟨m, hm⟩ : ∃ m, m = α + ρ + J * star β * J := ⟨_, rfl⟩
  have sm : star m = star α + star ρ + J * β * J := by simp [hm, hJ, mul_assoc]
  have mT : m * T = α := by simp [hm, add_mul, mul_assoc, h2, ρT, βJT]
  have Tm : T * star m = star α := by rw [← hT, ← star_mul, mT]
  refine ⟨m, ?_, mT, by simp [sm, add_mul, mul_assoc, s1, ρT', βJT'], ?_, ?_⟩
  · have a1 : star α * (J * α) = 0 := by rw [← h1, ← mul_assoc J, ← mul_assoc, h1, αJT, zero_mul]
    have a2 : star α * (J * ρ) = 0 := by rw [← s1, mul_assoc, TJρ, mul_zero]
    have a3 : star ρ * (J * α) = 0 := by rw [← h1, ← mul_assoc J, ← mul_assoc, ρJT', zero_mul]
    have a4 : star ρ * (star β * J) = 0 := by rw [← s4, mul_assoc, ← mul_assoc, ρT', zero_mul]
    have a5 : β * ρ = 0 := by rw [← h4, mul_assoc, Tρ, mul_zero]
    have a6 : β * (J * (star β * J)) = 0 := by
      rw [← s4, mul_assoc, ← mul_assoc J, ← mul_assoc, βJT', zero_mul]
    have a7 : star α * (star β * J) = T * J := by rw [← mul_assoc, s5]
    rw [sm, hm]
    simp only [add_mul, mul_add, mul_assoc, JJ, a1, a2, a3, a4, a5, a6, a7, hβα, ρJρ, mul_zero]
    simp only [hR, sub_mul, mul_assoc, hJJ, one_mul, mul_one]
    abel
  · simp [sm, add_mul, mul_add, mul_assoc, JJ, αJT, ρJT', h4]
  · have b1 : J * star m * J * (1 - J * T * J) = (T + R) * (J * star m * J * (1 - J * T * J)) := by
      have : J * T * J * (J * star m * J * (1 - J * T * J)) = 0 := by
        simp only [mul_assoc, JJ]
        rw [← mul_assoc T, Tm, mul_sub, JJ, mul_one, mul_sub, ← mul_assoc (star α), s1, sub_self, mul_zero]
      rw [show T + R = 1 - J * T * J by rw [hR]; abel, sub_mul, this, one_mul, sub_zero]
    have αR : α * R = 0 := by rw [← h2, mul_assoc, TR, mul_zero]
    have βJR : star β * (J * R) = 0 := by rw [← s3, mul_assoc, TJR, mul_zero]
    have mR : m * R = ρ := by simp [hm, add_mul, mul_assoc, αR, ρR, βJR]
    have b2 : T * ((p - m) * (T + R)) = (p - m) * (T + R) := by
      rw [← hρ] at pR
      simp only [sub_mul, mul_add, mT, mR, mul_sub, h1, Tρ]
      rw [← mul_assoc T p T, hpT]
      conv_rhs => rw [pR]
      abel
    rw [mul_assoc (p - m), b1, ← mul_assoc (p - m), ← mul_assoc T, b2]
end GlobalTheory.RealIwasawa
