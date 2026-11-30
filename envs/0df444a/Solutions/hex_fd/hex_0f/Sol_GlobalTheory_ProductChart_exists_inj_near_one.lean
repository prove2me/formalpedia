-- Prove2me | solution 1 for GlobalTheory.ProductChart.exists_inj_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:02:51.337804+00:00
-- url     : https://prove2.me/submissions/63d52538-a4c2-4f3f-80c6-6166ff84f5c1

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_f4.hex_dc.Thm_GlobalTheory_ProductChart_ip_apply
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_ProductChart_ip_symm
import Theorems.hex_70.hex_4f.Thm_GlobalTheory_ProductChart_coords_apply
import Theorems.hex_e2.hex_97.Thm_GlobalTheory_ProductChart_inG_conjTranspose
import Theorems.hex_ee.hex_16.Thm_GlobalTheory_ProductChart_eq_zero_of_ip
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace GlobalTheory.ProductChart
theorem _root_.solution {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ i, inG ε (E i))
    (hE : ∀ i j, ip (E i) (E j) = if i = j then 1 else 0) :
    ∃ ρ > 0, ∀ g h : Matrix (Fin n) (Fin n) ℂ, inUJ ε g → inUJ ε h → ‖g - 1‖ ≤ ρ → ‖h - 1‖ ≤ ρ →
      coords E g = coords E h → g = h := by
  set J := Jm ε with hJ
  have hJJ : J * J = 1 := Jm_mul_self ε
  have hJh : Jᴴ = J := Jm_conjTranspose ε
  have hJw : ∀ w : Matrix (Fin n) (Fin n) ℂ, J * (J * w) = w := fun w => by
    rw [← mul_assoc, hJJ, one_mul]
  refine ⟨1 / (2 * (‖J‖ * ‖J‖ + 1)), by positivity, fun g h hg hh hg1 hh1 hc => ?_⟩
  set ρ := 1 / (2 * (‖J‖ * ‖J‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ * (‖J‖ * ‖J‖ + 1) = 1 / 2 := by rw [hρ]; field_simp
  set D := g - h with hD
  have hD0 : ∀ i, ip D (E i) = 0 := fun i => by
    rw [← coords_apply, hD, map_sub, hc, sub_self]; rfl
  have hX : inG ε (D - J * Dᴴ * J) := by
    unfold inG
    rw [← hJ]
    simp only [conjTranspose_sub, conjTranspose_mul, hJh, conjTranspose_conjTranspose, sub_mul,
      mul_sub, mul_assoc, hJJ, hJw, mul_one]
    abel
  have hX0 : D - J * Dᴴ * J = 0 := by
    refine eq_zero_of_ip hG hE hX fun i => ?_
    have : ip (J * Dᴴ * J) (E i) = -ip D (E i) := by
      rw [ip_symm D, ip_apply, ip_apply, inG_conjTranspose (hG i), ← hJ]
      simp only [mul_neg, trace_neg, Complex.neg_re, mul_assoc, hJw]
      rw [Matrix.trace_mul_comm]
      simp only [mul_assoc, hJJ, mul_one]
      rw [Matrix.trace_mul_comm]
    rw [map_sub, LinearMap.sub_apply, this, hD0]; simp
  have hg' : gᴴ * J * g = J := hg
  have hh' : hᴴ * J * h = J := hh
  have h1 : Dᴴ * J * g + hᴴ * J * D = 0 := by
    rw [hD, conjTranspose_sub, sub_mul, sub_mul, mul_sub, hg', hh']; abel
  have h2 : D + D = -(J * Dᴴ * J * (g - 1) + J * (h - 1)ᴴ * J * D) := by
    have h3 : J * Dᴴ * J = D := (sub_eq_zero.1 hX0).symm
    have h4 := congrArg (J * ·) h1
    simp only [mul_add, mul_zero, ← mul_assoc] at h4
    rw [conjTranspose_sub h 1, conjTranspose_one]
    simp only [mul_sub, sub_mul, mul_one, hJJ, one_mul]
    rw [eq_neg_iff_add_eq_zero, ← h4, h3]; abel
  have h5 : ‖J * Dᴴ * J * (g - 1)‖ ≤ ‖J‖ * ‖D‖ * ‖J‖ * ρ := by
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
  have h6 : ‖J * (h - 1)ᴴ * J * D‖ ≤ ‖J‖ * ρ * ‖J‖ * ‖D‖ := by
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    gcongr
  have h7 : ‖D + D‖ = 2 * ‖D‖ := by rw [← two_smul ℝ D, norm_smul]; simp
  have h8 := norm_add_le (J * Dᴴ * J * (g - 1)) (J * (h - 1)ᴴ * J * D)
  rw [← norm_neg, ← h2, h7] at h8
  have h9 : ‖D‖ * (ρ * (‖J‖ * ‖J‖ + 1)) = ‖D‖ * (1 / 2) := by rw [hρ1]
  have h10 : 0 ≤ ‖D‖ * ρ := by positivity
  have : ‖D‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
end GlobalTheory.ProductChart
