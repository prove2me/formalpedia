-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.suppSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:04:00.079043+00:00
-- url     : https://prove2.me/submissions/d3c44379-9ac5-4c37-90b4-2cf00144085e

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
import Theorems.hex_01.hex_98.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_nonneg
import Theorems.hex_6d.hex_7d.Thm_GlobalTheory_CompanionTheory_SuppBound_bounded_of_conj
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_CompanionTheory_SuppBound_contraction_dichotomy
import Theorems.hex_07.hex_aa.Thm_GlobalTheory_CompanionTheory_SuppBound_lg_eq
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_CompanionTheory_SuppBound_real_coe_smul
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
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution : PositivityTheory.RgBcC.SuppSt := by
  intro n z hz hinj R
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (Real.exp R) 1 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hME : Real.exp R ≤ M := by rw [hMdef]; exact le_max_left _ _
  obtain ⟨C, hC⟩ := bounded_of_conj z hz hinj (n * cmp M n)
  refine ⟨Real.log (1 + 2 * max (bnd M n) C), ?_⟩
  intro s hs x hx y hy hc hlg
  obtain ⟨hs0, hs1⟩ := hs
  have hxd : Matrix.det (x : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := hx
  have hyd : Matrix.det (y : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := hy
  have hxu : IsUnit (Matrix.det (x : Matrix (Fin n) (Fin n) ℂ)) := isUnit_iff_ne_zero.2 hxd
  have hyu : IsUnit (Matrix.det (y : Matrix (Fin n) (Fin n) ℂ)) := isUnit_iff_ne_zero.2 hyd
  have hx1 : x * x⁻¹ = 1 := Matrix.mul_nonsing_inv x hxu
  have hx2 : x⁻¹ * x = 1 := Matrix.nonsing_inv_mul x hxu
  have hy1 : y * y⁻¹ = 1 := Matrix.mul_nonsing_inv y hyu
  have hy2 : y⁻¹ * y = 1 := Matrix.nonsing_inv_mul y hyu
  have hdd1 : diagonal z * (diagonal z)ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz a]
    norm_num
  have hdd2 : (diagonal z)ᴴ * diagonal z = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', hz a]
    norm_num
  have hinvA : (x⁻¹ * diagonal z * (yᴴ)⁻¹)⁻¹ = yᴴ * (diagonal z)ᴴ * x := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.conjTranspose_nonsing_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (y⁻¹ᴴ) yᴴ, ← conjTranspose_mul, hy1, conjTranspose_one, Matrix.one_mul,
      ← mul_assoc (diagonal z), hdd1, Matrix.one_mul, hx2]
  have hlg' := hlg
  rw [lg_eq, hinvA, ← Matrix.conjTranspose_nonsing_inv] at hlg'
  have hf1 := fr_nonneg (x⁻¹ * diagonal z * y⁻¹ᴴ)
  have hf2 := fr_nonneg (yᴴ * (diagonal z)ᴴ * x)
  rw [Real.log_le_iff_le_exp (by linarith)] at hlg'
  have hA : fr (x⁻¹ * diagonal z * y⁻¹ᴴ) ≤ M := by linarith
  have hN : fr (yᴴ * (diagonal z)ᴴ * x) ≤ M := by linarith
  have hc' : x * xᴴ = s • (y * yᴴ) + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [real_coe_smul, real_coe_smul] at hc
    exact hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbnd0 : 0 ≤ bnd M n := by
    unfold bnd
    have : 0 ≤ M * (2 * M * n + n + 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have key : fr y ≤ max (bnd M n) C ∧ fr y⁻¹ ≤ max (bnd M n) C := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : ∀ A : Matrix (Fin 0) (Fin 0) ℂ, fr A = 0 := fun A => by simp [fr]
      rw [h0, h0]
      exact ⟨le_max_of_le_left hbnd0, le_max_of_le_left hbnd0⟩
    · rcases contraction_dichotomy hn hx1 hx2 hy1 hy2 hdd1 hdd2 hs0 hs1 hM hc' hA hN with h | h
      · exact ⟨le_max_of_le_left h.1, le_max_of_le_left h.2⟩
      · obtain ⟨h1, h2⟩ := hC y y⁻¹ hy1 hy2 h.1 h.2
        exact ⟨le_max_of_le_right h1, le_max_of_le_right h2⟩
  rw [lg_eq]
  apply Real.log_le_log (by linarith [fr_nonneg y, fr_nonneg y⁻¹])
  linarith [key.1, key.2]
end GlobalTheory.CompanionTheory.SuppBound
