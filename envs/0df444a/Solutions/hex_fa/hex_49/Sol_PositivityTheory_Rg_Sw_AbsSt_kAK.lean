-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.kAK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:36:09.691313+00:00
-- url     : https://prove2.me/submissions/1a616a3f-6ed5-42a6-b6fa-c9d9d5ba8fb8

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_e4.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramDiagUnitary
import Definitions.hex_e3.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyMulConjTranspose
import Definitions.hex_c5.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyInverseConjTransposeMulApply
import Theorems.hex_66.hex_ef.Thm_PositivityTheory_Rg_Sw_AbsSt_cayley_inverse_conjTranspose
import Theorems.hex_ab.hex_56.Thm_PositivityTheory_Rg_Sw_AbsSt_JJ_eq
import Theorems.hex_5c.hex_82.Thm_PositivityTheory_Rg_Sw_AbsSt_cayley_conjTranspose_mul_apply
import Theorems.hex_3e.hex_20.Thm_PositivityTheory_Rg_Sw_AbsSt_cayley_inverse_mul_apply
import Theorems.hex_12.hex_99.Thm_PositivityTheory_Rg_Sw_AbsSt_cayley_mul_inverse_apply
import Theorems.hex_77.hex_df.Thm_PositivityTheory_Rg_Sw_AbsSt_mR_mkGR
import Theorems.hex_9b.hex_b3.Thm_PositivityTheory_Rg_Sw_AbsSt_conj_G
import Theorems.hex_9a.hex_46.Thm_PositivityTheory_Rg_Sw_AbsSt_conj_U
import Theorems.hex_d4.hex_ee.Thm_PositivityTheory_Rg_Sw_AbsSt_block_unitary_preserves_form
import Theorems.hex_9d.hex_53.Thm_PositivityTheory_Rg_Sw_AbsSt_blk_U
import Theorems.hex_55.hex_fe.Thm_PositivityTheory_Rg_Sw_AbsSt_diag_real_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_ad.hex_38.Thm_PositivityTheory_Rg_Sw_KAKA_gram_diag_unitary
import Theorems.hex_2f.hex_10.Thm_PositivityTheory_Rg_Sw_KAKA_gram_eigen
import Theorems.hex_6c.hex_97.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_conjTranspose_eq
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_mul_inverse
import Theorems.hex_cc.hex_d1.Thm_PositivityTheory_Rg_Sw_KAKB_complex_structure_cayley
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
open scoped Matrix
open Matrix
noncomputable section
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.KAKA PositivityTheory.Rg.Sw.KAKB
variable {n : ℕ}
private theorem coshSinh_conjTranspose_mul_S0_mul_eq_S0 (X : Fin n → ℝ) :
    (fromBlocks (diagonal fun j => (Real.cosh (X j) : ℂ)) (diagonal fun j => (Real.sinh (X j) : ℂ))
        (diagonal fun j => (Real.sinh (X j) : ℂ)) (diagonal fun j => (Real.cosh (X j) : ℂ)))ᴴ * S0 n *
      fromBlocks (diagonal fun j => (Real.cosh (X j) : ℂ)) (diagonal fun j => (Real.sinh (X j) : ℂ))
        (diagonal fun j => (Real.sinh (X j) : ℂ)) (diagonal fun j => (Real.cosh (X j) : ℂ)) = S0 n := by
  rw [fromBlocks_conjTranspose, diag_real_conj, diag_real_conj, S0, fromBlocks_multiply,
    fromBlocks_multiply]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    by_cases h : i = j
    · subst h
      simp [diagonal_apply, Matrix.one_apply]
      all_goals first
        | ring1
        | linear_combination Complex.cosh_sq (X i : ℂ)
        | linear_combination -Complex.cosh_sq (X i : ℂ)
    · simp [diagonal_apply, Matrix.one_apply, h]
private theorem coshSinh_blocks_mul_C1_eq_exp_diag (X : Fin n → ℝ) :
    C0 n * fromBlocks (diagonal fun j => (Real.cosh (X j) : ℂ)) (diagonal fun j => (Real.sinh (X j) : ℂ))
        (diagonal fun j => (Real.sinh (X j) : ℂ)) (diagonal fun j => (Real.cosh (X j) : ℂ)) * C1 n =
      fromBlocks (diagonal fun j => (Real.exp (1 * X j) : ℂ)) 0 0
        (diagonal fun j => (Real.exp (-(1 * X j)) : ℂ)) := by
  rw [C1, cayley_conjTranspose_eq, C0, Matrix.mul_smul, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    by_cases h : i = j
    · subst h
      simp [diagonal_apply, Matrix.one_apply, ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
      all_goals first
        | ring1
        | linear_combination (Complex.sinh (X i : ℂ) - Complex.cosh (X i : ℂ)) * Complex.I_sq
    · simp [diagonal_apply, Matrix.one_apply, h]
private theorem exists_unitary_coshSinh_decomposition (N : M2 n) (hN : Nᴴ * S0 n * N = S0 n) :
    ∃ (U1 U2 W V : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → ℝ),
      U1ᴴ * U1 = 1 ∧ U2ᴴ * U2 = 1 ∧ Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧
      N = fromBlocks U1 0 0 U2 *
        fromBlocks (diagonal fun j => (Real.cosh (X j) : ℂ)) (diagonal fun j => (Real.sinh (X j) : ℂ))
          (diagonal fun j => (Real.sinh (X j) : ℂ)) (diagonal fun j => (Real.cosh (X j) : ℂ)) *
        fromBlocks W 0 0 V := by
  set P := N.toBlocks₁₁ with hPd
  set Q := N.toBlocks₁₂ with hQd
  set R := N.toBlocks₂₁ with hRd
  set S := N.toBlocks₂₂ with hSd
  have hNb : N = fromBlocks P Q R S := (fromBlocks_toBlocks N).symm
  have e := hN
  rw [hNb, fromBlocks_conjTranspose, S0, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at e
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    add_zero, zero_add] at e
  obtain ⟨e1, e2, -, e4⟩ := e
  have e1' : Pᴴ * P = 1 + Rᴴ * R := by
    rw [← e1]
    abel
  have e2' : Pᴴ * Q = Rᴴ * S := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact e2)
  have e4' : Qᴴ * Q - Sᴴ * S = -1 := by
    rw [sub_eq_add_neg]
    exact e4
  obtain ⟨W, l, hW1, hW2, hl⟩ := gram_eigen R
  have hl0 : ∀ j, 0 ≤ l j := by
    intro j
    open scoped ComplexOrder in
    have hp := (posSemidef_conjTranspose_mul_self (R * W)).diag_nonneg (i := j)
    open scoped ComplexOrder in
    rw [hl, diagonal_apply_eq] at hp
    open scoped ComplexOrder in
    exact Complex.zero_le_real.mp hp
  set X : Fin n → ℝ := fun j => Real.arsinh (Real.sqrt (l j)) with hXd
  have hs2 : ∀ j, Real.sinh (X j) ^ 2 = l j := fun j => by
    simp only [hXd, Real.sinh_arsinh, Real.sq_sqrt (hl0 j)]
  have hc2 : ∀ j, Real.cosh (X j) ^ 2 = 1 + l j := fun j => by
    rw [Real.cosh_sq, hs2]
    ring
  obtain ⟨U2, hU2, hRW⟩ := gram_diag_unitary (R * W) (fun j => Real.sinh (X j)) (by
    rw [hl]
    congr 1
    funext j
    simp only [hs2])
  have hPW : (P * W)ᴴ * (P * W) = diagonal fun j => ((Real.cosh (X j) ^ 2 : ℝ) : ℂ) := by
    have h1 : (P * W)ᴴ * (P * W) = Wᴴ * W + (R * W)ᴴ * (R * W) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ P W, e1', Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    rw [h1, hW1, hl, ← diagonal_one, diagonal_add]
    congr 1
    funext j
    rw [hc2]
    push_cast
    ring
  obtain ⟨U1, hU1, hPW'⟩ := gram_diag_unitary (P * W) (fun j => Real.cosh (X j)) hPW
  set cX : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (Real.cosh (X j) : ℂ) with hcXd
  set sX : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (Real.sinh (X j) : ℂ) with hsXd
  have hPc : P * W = U1 * cX := hPW'
  have hRs : R * W = U2 * sX := hRW
  have hcH : cXᴴ = cX := by
    rw [hcXd]
    exact diag_real_conj (fun j => Real.cosh (X j))
  have hsH : sXᴴ = sX := by
    rw [hsXd]
    exact diag_real_conj (fun j => Real.sinh (X j))
  have hU1' : U1 * U1ᴴ = 1 := mul_eq_one_comm.mp hU1
  have hU2' : U2 * U2ᴴ = 1 := mul_eq_one_comm.mp hU2
  have hcross : cX * (U1ᴴ * Q) = sX * (U2ᴴ * S) := by
    have h1 : (P * W)ᴴ * Q = (R * W)ᴴ * S := by
      simp only [conjTranspose_mul, Matrix.mul_assoc, e2']
    rw [hPc, hRs, conjTranspose_mul, conjTranspose_mul, hcH, hsH] at h1
    simpa only [Matrix.mul_assoc] using h1
  set cI : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((Real.cosh (X j) : ℂ))⁻¹ with hcId
  have hcne : ∀ j, (Real.cosh (X j) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (Real.cosh_pos (X j)).ne'
  have hcI : cI * cX = 1 := by
    rw [hcId, hcXd, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (hcne j)
  have hcI' : cX * cI = 1 := by
    rw [hcId, hcXd, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hcne j)
  have hcomm : cI * sX = sX * cI := by
    rw [hcId, hsXd, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext j
    ring
  obtain ⟨V, hVd⟩ : ∃ V, V = cI * (U2ᴴ * S) := ⟨_, rfl⟩
  have hQ' : U1ᴴ * Q = sX * V := by
    calc U1ᴴ * Q = cI * cX * (U1ᴴ * Q) := by rw [hcI, Matrix.one_mul]
      _ = cI * (sX * (U2ᴴ * S)) := by rw [Matrix.mul_assoc, hcross]
      _ = sX * V := by rw [hVd, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hS' : U2ᴴ * S = cX * V := by
    calc U2ᴴ * S = cX * cI * (U2ᴴ * S) := by rw [hcI', Matrix.one_mul]
      _ = cX * V := by rw [hVd, Matrix.mul_assoc]
  have hd : sX * sX - cX * cX = -1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [hsXd, hcXd, diagonal_apply]
      linear_combination -Complex.cosh_sq (X i : ℂ)
    · simp [hsXd, hcXd, diagonal_apply, h]
  have hV : Vᴴ * V = 1 := by
    have hQQ : (U1ᴴ * Q)ᴴ * (U1ᴴ * Q) = Qᴴ * Q := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U1,
        hU1', Matrix.one_mul]
    have hSS : (U2ᴴ * S)ᴴ * (U2ᴴ * S) = Sᴴ * S := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U2,
        hU2', Matrix.one_mul]
    have h := e4'
    rw [← hQQ, ← hSS, hQ', hS', conjTranspose_mul, conjTranspose_mul, hsH, hcH] at h
    have h2 : Vᴴ * (sX * sX - cX * cX) * V = -1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simpa only [Matrix.mul_assoc] using h
    rw [hd, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_inj] at h2
    exact h2
  refine ⟨U1, U2, Wᴴ, V, X, hU1, hU2, by rw [conjTranspose_conjTranspose]; exact hW2, hV, ?_⟩
  rw [hNb, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc P = P * W * Wᴴ := by rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
      _ = U1 * cX * Wᴴ := by rw [hPc]
  · rw [Matrix.mul_assoc, ← hQ', ← Matrix.mul_assoc, hU1', Matrix.one_mul]
  · calc R = R * W * Wᴴ := by rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
      _ = U2 * sX * Wᴴ := by rw [hRs]
  · rw [Matrix.mul_assoc, ← hS', ← Matrix.mul_assoc, hU2', Matrix.one_mul]
end PositivityTheory.Rg.Sw.AbsSt
end
end

set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.KAKA PositivityTheory.Rg.Sw.KAKB
variable {n : ℕ}
set_option maxHeartbeats 2000000
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : KAK := by
  intro n y
  have hY : InG (mR y) := y.2
  have hYJ : ∀ Z : M2 n, (mR y)ᴴ * (JJ n * (mR y * Z)) = JJ n * Z := fun Z => by
    have e : (mR y)ᴴ * JJ n * mR y = JJ n := hY
    simp only [← Matrix.mul_assoc, e]
  have hJ' : ∀ Z : M2 n, C0 n * (S0 n * (C1 n * Z)) = (-Complex.I) • (JJ n * Z) := fun Z => by
    rw [JJ_eq]
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    match_scalars
    simp [Complex.I_mul_I]
  have hN : (C1 n * mR y * C0 n)ᴴ * S0 n * (C1 n * mR y * C0 n) = S0 n := by
    simp only [conjTranspose_mul, cayley_inverse_conjTranspose, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      hJ', hYJ, complex_structure_cayley, cayley_conjTranspose_mul_apply, smul_smul]
    match_scalars
    simp [Complex.I_mul_I]
    all_goals ring_nf
    all_goals simp [Complex.I_sq]
  obtain ⟨U1, U2, W, V, X, hU1, hU2, hW, hV, hdec⟩ := exists_unitary_coshSinh_decomposition _ hN
  have hK1G := conj_G _ (block_unitary_preserves_form U1 U2 hU1 hU2)
  have hK1U := conj_U _ (blk_U U1 U2 hU1 hU2)
  have hK2G := conj_G _ (block_unitary_preserves_form W V hW hV)
  have hK2U := conj_U _ (blk_U W V hW hV)
  have hAG := conj_G _ (coshSinh_conjTranspose_mul_S0_mul_eq_S0 X)
  refine ⟨mkGR _ hK1G, mkGR _ hK2G, mkGR _ hAG, X, ?_, ?_, ?_, ?_⟩
  · show InK (mR (mkGR _ hK1G))
    rw [mR_mkGR]
    exact ⟨hK1G, hK1U⟩
  · show InK (mR (mkGR _ hK2G))
    rw [mR_mkGR]
    exact ⟨hK2G, hK2U⟩
  · show mR (mkGR _ hAG) = _
    rw [mR_mkGR]
    exact coshSinh_blocks_mul_C1_eq_exp_diag X
  · apply Subtype.ext
    apply Units.ext
    show mR y = mR (mkGR _ hK1G) * mR (mkGR _ hAG) * mR (mkGR _ hK2G)
    rw [mR_mkGR, mR_mkGR, mR_mkGR]
    have hYe : mR y = C0 n * (C1 n * mR y * C0 n) * C1 n := by
      simp only [Matrix.mul_assoc, cayley_mul_inverse, Matrix.mul_one, cayley_mul_inverse_apply]
    conv_lhs => rw [hYe, hdec]
    simp only [Matrix.mul_assoc, cayley_inverse_mul_apply]
end PositivityTheory.Rg.Sw.AbsSt
