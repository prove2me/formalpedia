-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:53:11.257992+00:00
-- url     : https://prove2.me/submissions/718aa985-bad0-4bc5-947a-c7576493508a

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution {Y Z F u : Matrix (Fin r) (Fin r) ℂ} (c : ℂ) (hu : IsUnit u.det) (hF : Fᴴ = F) (hFF : F * F = F)
    (hYZ : Yᴴ * Z = 1 - F) (hZY : Y * Zᴴ = 1 - F) (hFY : F * Y = 0) (hYF : Y * F = 0) (hFZ : F * Z = 0) (hZF : Z * F = 0)
    (huF : u * F = F * u) :
    (c • F) * u = (Y * (u⁻¹)ᴴ * Zᴴ + F * u) * (c • F) ∧ Y * (u⁻¹)ᴴ = (Y * (u⁻¹)ᴴ * Zᴴ + F * u) * Y ∧
    Z * u = ((Y * (u⁻¹)ᴴ * Zᴴ + F * u)⁻¹)ᴴ * Z ∧ (c • F) * (u⁻¹)ᴴ = ((Y * (u⁻¹)ᴴ * Zᴴ + F * u)⁻¹)ᴴ * (c • F) := by
  have hui1 : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hu
  have hui2 : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u hu
  have hA1 : (u⁻¹)ᴴ * uᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hui1, Matrix.conjTranspose_one]
  have hZhF : Zᴴ * F = 0 := by
    have h0 := congrArg Matrix.conjTranspose hFZ
    rwa [Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_zero] at h0
  have hYhF : Yᴴ * F = 0 := by
    have h0 := congrArg Matrix.conjTranspose hFY
    rwa [Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_zero] at h0
  have hZhY : Zᴴ * Y = 1 - F := by
    have h0 := congrArg Matrix.conjTranspose hYZ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hF] at h0
  have huiF : u⁻¹ * F = F * u⁻¹ := by
    calc u⁻¹ * F = u⁻¹ * F * (u * u⁻¹) := by rw [hui1, Matrix.mul_one]
      _ = u⁻¹ * (F * u) * u⁻¹ := by simp only [Matrix.mul_assoc]
      _ = u⁻¹ * (u * F) * u⁻¹ := by rw [huF]
      _ = F * u⁻¹ := by rw [← Matrix.mul_assoc u⁻¹, hui2, Matrix.one_mul]
  have hAF : (u⁻¹)ᴴ * F = F * (u⁻¹)ᴴ := by
    have h0 := congrArg Matrix.conjTranspose huiF
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF] at h0
    exact h0.symm
  have t1 : Y * (u⁻¹)ᴴ * Zᴴ * (Y * uᴴ * Zᴴ) = 1 - F := by
    calc Y * (u⁻¹)ᴴ * Zᴴ * (Y * uᴴ * Zᴴ) = Y * (u⁻¹)ᴴ * (Zᴴ * Y) * uᴴ * Zᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Y * ((u⁻¹)ᴴ * uᴴ) * Zᴴ - Y * (F * (u⁻¹)ᴴ) * uᴴ * Zᴴ := by
          rw [hZhY, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, ← hAF]
          simp only [Matrix.mul_assoc]
      _ = Y * Zᴴ := by
          rw [hA1, Matrix.mul_one, ← Matrix.mul_assoc Y F, hYF, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul, sub_zero]
      _ = 1 - F := hZY
  have t2 : Y * (u⁻¹)ᴴ * Zᴴ * (F * u⁻¹) = 0 := by
    calc Y * (u⁻¹)ᴴ * Zᴴ * (F * u⁻¹) = Y * (u⁻¹)ᴴ * (Zᴴ * F) * u⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZhF, Matrix.mul_zero, Matrix.zero_mul]
  have t3 : F * u * (Y * uᴴ * Zᴴ) = 0 := by
    calc F * u * (Y * uᴴ * Zᴴ) = u * (F * Y) * uᴴ * Zᴴ := by rw [← huF]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFY, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have t4 : F * u * (F * u⁻¹) = F := by
    calc F * u * (F * u⁻¹) = F * (u * F) * u⁻¹ := by simp only [Matrix.mul_assoc]
      _ = F := by rw [huF, ← Matrix.mul_assoc, hFF, Matrix.mul_assoc, hui1, Matrix.mul_one]
  have hinv : (Y * (u⁻¹)ᴴ * Zᴴ + F * u) * (Y * uᴴ * Zᴴ + F * u⁻¹) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, t1, t2, t3, t4]
    abel
  have hvinv : (Y * (u⁻¹)ᴴ * Zᴴ + F * u)⁻¹ = Y * uᴴ * Zᴴ + F * u⁻¹ := Matrix.inv_eq_right_inv hinv
  have hvH : (Y * uᴴ * Zᴴ + F * u⁻¹)ᴴ = Z * u * Yᴴ + (u⁻¹)ᴴ * F := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hF]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have e0 : Y * (u⁻¹)ᴴ * Zᴴ * F = 0 := by rw [Matrix.mul_assoc, hZhF, Matrix.mul_zero]
    rw [Matrix.add_mul, e0, zero_add, Matrix.mul_assoc, huF, ← Matrix.mul_assoc, hFF]
  · have e1 : Y * (u⁻¹)ᴴ * Zᴴ * Y = Y * (u⁻¹)ᴴ := by
      rw [Matrix.mul_assoc, hZhY, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hAF,
        ← Matrix.mul_assoc, hYF, Matrix.zero_mul, sub_zero]
    have e2 : F * u * Y = 0 := by rw [← huF, Matrix.mul_assoc, hFY, Matrix.mul_zero]
    rw [Matrix.add_mul, e1, e2, add_zero]
  · have e1 : Z * u * Yᴴ * Z = Z * u := by
      rw [Matrix.mul_assoc, hYZ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, huF,
        ← Matrix.mul_assoc, hZF, Matrix.zero_mul, sub_zero]
    have e2 : (u⁻¹)ᴴ * F * Z = 0 := by rw [Matrix.mul_assoc, hFZ, Matrix.mul_zero]
    rw [hvinv, hvH, Matrix.add_mul, e1, e2, add_zero]
  · rw [hvinv, hvH, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_assoc (Z * u), hYhF, Matrix.mul_zero, zero_add, Matrix.mul_assoc, hFF, hAF]
end GlobalTheory.Amp.RConj
