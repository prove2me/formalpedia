-- Prove2me | solution 1 for GlobalTheory.DetExpP.det_half_one_add_exp_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:11.790792+00:00
-- url     : https://prove2.me/submissions/1725add4-6c82-4808-a44b-2c7984b4e20b

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_98.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
import Theorems.hex_88.hex_16.Thm_GlobalTheory_DetExpP_exists_svd_equiv
import Theorems.hex_24.hex_b8.Thm_GlobalTheory_DetExpP_det_half_one_add_hypMat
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
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_86.hex_1d.Thm_GlobalTheory_FockDecay_exp_diagP
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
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
import Theorems.hex_45.hex_cb.Thm_P2M_GlobalTheory_FockEmbExp_exp_reindex__b5240202000d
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
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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



set_option autoImplicit false
open scoped Matrix
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.DetExpP
namespace GlobalTheory.DetExpP
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : IsInP ε X) :
    ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp X * NormedSpace.exp X)).det = ((coshProd ε X ^ 2 : ℝ) : ℂ) := by
  classical
  let e : {i // ε i = true} ⊕ {i // ε i = false} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun i => by simp))).trans
      (Equiv.sumCompl (fun i => ε i = true))
  have he1 : ∀ a : {i // ε i = true}, e (Sum.inl a) = a.1 := fun a => rfl
  have he2 : ∀ b : {i // ε i = false}, e (Sum.inr b) = b.1 := fun b => rfl
  set x := offBlock ε X with hxd
  have hX' : Matrix.reindex e.symm e.symm X = Matrix.fromBlocks 0 x xᴴ 0 := by
    ext (a|a) (b|b)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he1,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      exact hX.2 _ _ (by rw [a.2, b.2])
    · simp [x, offBlock, he1, he2]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he1, he2,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, x, offBlock, Matrix.of_apply]
      exact (hX.1.apply _ _).symm
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he2,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      exact hX.2 _ _ (by rw [a.2, b.2])

  have hdet1 : ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp X * NormedSpace.exp X)).det =
      ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp (Matrix.fromBlocks 0 x xᴴ 0) *
        NormedSpace.exp (Matrix.fromBlocks 0 x xᴴ 0))).det := by
    rw [← Matrix.det_reindex_self e.symm, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_smul, map_add, map_one,
      map_mul, Matrix.coe_reindexAlgEquiv, ← GlobalTheory.FockEmbExp.exp_reindex', hX']

  set fm := Fintype.equivFin {i // ε i = true}
  set fk := Fintype.equivFin {i // ε i = false}
  set p := Fintype.card {i // ε i = true}
  set q := Fintype.card {i // ε i = false}
  obtain ⟨U, hU, V, hV, hx⟩ := exists_svd_equiv fm fk x
  set D := Matrix.of (fun a b => if ((fm a : ℕ) = (fk b : ℕ)) then
        (((Matrix.toEuclideanLin x).singularValues (fm a) : ℝ) : ℂ) else 0) with hDd
  set t : ℕ → ℝ := fun i => singVal ε X i with htd
  have ht : ∀ i, min p q ≤ i → t i = 0 := by
    intro i hi
    simp only [htd, singVal]
    rcases le_min_iff.mp (le_refl (min p q)) with ⟨h1, h2⟩
    by_cases hq : q ≤ i
    · apply LinearMap.singularValues_of_finrank_le
      simpa [q] using hq
    · have hp : p ≤ i := by omega
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      refine le_trans (Submodule.finrank_le _) ?_
      simpa [p] using hp
  set K : Matrix ({i // ε i = true} ⊕ {i // ε i = false}) ({i // ε i = true} ⊕ {i // ε i = false}) ℂ :=
    Matrix.fromBlocks U 0 0 V with hKd
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hKK : K * Kᴴ = 1 := by
    simp [hKd, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hUU, hVV]
  have hKK' : Kᴴ * K = 1 := by
    simp [hKd, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hUU', hVV']
  have hKinv : K⁻¹ = Kᴴ := Matrix.inv_eq_left_inv hKK'
  have hKu : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr (Matrix.isUnit_det_of_right_inverse hKK)
  set Y := Matrix.fromBlocks 0 D Dᴴ 0 with hYd
  have hXY : Matrix.fromBlocks 0 x xᴴ 0 = K * Y * K⁻¹ := by
    rw [hKinv, hx]
    simp [hKd, hYd, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hdet2 : ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp (Matrix.fromBlocks 0 x xᴴ 0) *
        NormedSpace.exp (Matrix.fromBlocks 0 x xᴴ 0))).det =
      ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp ((2 : ℝ) • Y))).det := by
    rw [hXY, Matrix.exp_conj K Y hKu]
    have h1 : K * NormedSpace.exp Y * K⁻¹ * (K * NormedSpace.exp Y * K⁻¹) =
        K * (NormedSpace.exp Y * NormedSpace.exp Y) * K⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det K).mp hKu)]
    have h2 : (2 : ℂ)⁻¹ • (1 + K * (NormedSpace.exp Y * NormedSpace.exp Y) * K⁻¹) =
        K * ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp Y * NormedSpace.exp Y)) * K⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hKu)]
    rw [h1, h2, Matrix.det_conj hKu, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), two_smul]

  let σ' : {i // ε i = true} ⊕ {i // ε i = false} ≃ Fin p ⊕ Fin q := Equiv.sumCongr fm fk
  have hYP : Matrix.reindex σ' σ' Y = GlobalTheory.FockDecay.diagP p q t := by
    ext (a|a) (b|b)
    · simp [σ', hYd, GlobalTheory.FockDecay.diagP]
    · simp [σ', hYd, hDd, GlobalTheory.FockDecay.diagP, GlobalTheory.FockDecay.rectDiag, htd, singVal, x]
    · simp [σ', hYd, hDd, GlobalTheory.FockDecay.diagP, GlobalTheory.FockDecay.rectDiag, htd, singVal, x]
    · simp [σ', hYd, GlobalTheory.FockDecay.diagP]
  have hs : Matrix.reindex σ' σ' ((2 : ℝ) • Y) = (2 : ℝ) • GlobalTheory.FockDecay.diagP p q t := by
    rw [← hYP]; ext; simp
  have hdet3 : ((2 : ℂ)⁻¹ • (1 + NormedSpace.exp ((2 : ℝ) • Y))).det =
      ((2 : ℂ)⁻¹ • (1 + GlobalTheory.FockDecay.hypMat p q t 2)).det := by
    rw [← Matrix.det_reindex_self σ', ← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_smul, map_add, map_one,
      Matrix.coe_reindexAlgEquiv, ← GlobalTheory.FockEmbExp.exp_reindex', hs, GlobalTheory.FockDecay.exp_diagP t ht]
  rw [hdet1, hdet2, hdet3, det_half_one_add_hypMat p q t ht]
  rfl
end GlobalTheory.DetExpP
