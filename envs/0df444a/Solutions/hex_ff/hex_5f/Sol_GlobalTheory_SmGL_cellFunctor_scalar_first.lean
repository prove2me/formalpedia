-- Prove2me | solution 1 for GlobalTheory.SmGL.cellFunctor_scalar_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:15.7233+00:00
-- url     : https://prove2.me/submissions/846b222d-3f15-4b67-a9d6-67e9f29fdb3c

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarFirst
import Theorems.hex_32.hex_6b.Thm_GlobalTheory_SmGL_CellScalarFirst_det_scalar
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_SmGL_CellScalarFirst_extTensor_detRep_apply
import Theorems.hex_2d.hex_52.Thm_GlobalTheory_SmGL_CellScalarFirst_indSpace_law
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_6d.hex_79.Thm_GlobalTheory_SmGL_relEmb_apply
import Theorems.hex_59.hex_19.Thm_GlobalTheory_SmGL_relJac_mk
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory.SmGL.CellScalarFirst
namespace GlobalTheory.SmGL
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
    (B : SizeMatrix (Two (Fin u) (Fin (v + 1))) (Two (Fin 1) (Fin (u + v)))), B.1 false false = 1 →
    ∀ (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin u) (Fin (v + 1)) i)
      (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j) (ϖ : kˣ)
      (w : smoothPart (ind (relParab k g) ((twist ((relJac f ((extTensor (detRep (Fin u) χ₁)
        (detRep (Fin (v + 1)) χ₂)).comp (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)).comp
          (swapBlocks k fun i j => Fin (B.1 i j))) (relDeltaHalf k fun j i => Fin (B.1 i j))).comp (relProj k g)))),
      cellFunctor f g ((extTensor (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)).comp
        (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)
          (leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) w =
        (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • w := by
  intro k _ _ _ _ χ₁ χ₂ u v B hB f g ϖ w

  have hrow : B.1 false false + B.1 false true = u := by
    have h := B.2.1 false
    simp [Fintype.sum_bool] at h
    omega
  have hcol : B.1 false false + B.1 true false = 1 := by
    have h := B.2.2 false
    simp [Fintype.sum_bool] at h
    omega
  have h10 : B.1 true false = 0 := by omega
  have hz : leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) ∈ relParab k g := by
    refine (Subgroup.mem_pi _).2 fun j _ => ?_
    cases j
    · refine mem_parab.2 fun i j h => ?_
      obtain rfl : i = j := Subsingleton.elim _ _
      exact absurd h (lt_irrefl _)
    · exact one_mem _
  have hcomm : ∀ x : Levi k (Two (Fin 1) (Fin (u + v))), x * leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) =
      leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) * x := by
    intro x
    funext j
    cases j
    · ext a b
      show ((x false * GeneralLinearGroup.scalar (Fin 1) ϖ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) a b =
        ((GeneralLinearGroup.scalar (Fin 1) ϖ * x false : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) a b
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha hb
      simp [GeneralLinearGroup.scalar, Matrix.mul_apply, mul_comm]
    · show x true * 1 = 1 * x true
      rw [mul_one, one_mul]
  have hp1 : ∀ i, relProj k g (⟨_, hz⟩ : relParab k g) true i = 1 := by
    intro i
    ext a b
    rw [show (relProj k g (⟨_, hz⟩ : relParab k g) true i : Matrix _ _ k) a b =
      ((1 : GL (Fin (u + v)) k) : Matrix _ _ k) (g true ⟨i, a⟩) (g true ⟨i, b⟩) from rfl]
    have hinj : g true ⟨i, a⟩ = g true ⟨i, b⟩ ↔ a = b :=
      ((g true).injective.comp sigma_mk_injective).eq_iff
    simp only [Units.val_one, Matrix.one_apply, hinj]
  have hp0 : ∀ i, relProj k g (⟨_, hz⟩ : relParab k g) false i = GeneralLinearGroup.scalar _ ϖ := by
    intro i
    ext a b
    rw [show (relProj k g (⟨_, hz⟩ : relParab k g) false i : Matrix _ _ k) a b =
      ((GeneralLinearGroup.scalar (Fin 1) ϖ : GL (Fin 1) k) : Matrix _ _ k) (g false ⟨i, a⟩) (g false ⟨i, b⟩) from rfl]
    have h' : (⟨i, a⟩ : Σ j, Fin (B.1 j false)) = ⟨i, b⟩ := (g false).injective (Subsingleton.elim _ _)
    have hab : a = b := eq_of_heq (Sigma.mk.inj_iff.1 h').2
    subst hab
    simp [GeneralLinearGroup.scalar]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have e1 : w.1.1 (x * leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) =
      (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • w.1.1 x := by
    refine (congrArg w.1.1 (hcomm x)).trans ?_
    refine (indSpace_law _ _ w.1 ⟨_, hz⟩ x).trans ?_
    generalize w.1.1 x = y
    rw [MonoidHom.comp_apply, twist_apply]
    generalize relProj k g (⟨_, hz⟩ : relParab k g) = p at hp0 hp1 ⊢
    have hft : (B.1 false true : ℂ) = (u : ℂ) - 1 := by
      have h' : (u : ℂ) = (B.1 false true : ℂ) + 1 := by
        have : B.1 false true + 1 = u := by omega
        exact_mod_cast this.symm
      rw [h']; ring
    have hδ' : relDeltaHalf k (fun j i => Fin (B.1 i j)) p = 1 := by
      rw [relDeltaHalf_apply, Fintype.prod_bool]
      have ht : p true = 1 := funext hp1
      rw [ht, map_one, one_mul, deltaHalf_apply, Fintype.prod_bool]
      simp only [hp0, det_scalar, h10, pow_zero, map_one, one_mul]
      simp [modExp, Finset.sum_filter, h10]
    have hq00 : swapBlocks k (fun i j => Fin (B.1 i j)) p false false = GeneralLinearGroup.scalar _ ϖ :=
      hp0 false
    have hq01 : swapBlocks k (fun i j => Fin (B.1 i j)) p false true = 1 := hp1 false
    have hq10 : swapBlocks k (fun i j => Fin (B.1 i j)) p true false = GeneralLinearGroup.scalar _ ϖ :=
      hp0 true
    have hq11 : swapBlocks k (fun i j => Fin (B.1 i j)) p true true = 1 := hp1 true
    have hδ : relDeltaHalf k (fun i j => Fin (B.1 i j)) (swapBlocks k (fun i j => Fin (B.1 i j)) p) =
        absPow k (((u : ℂ) - 1) / 2) ϖ := by
      rw [relDeltaHalf_apply, Fintype.prod_bool, deltaHalf_apply, deltaHalf_apply, Fintype.prod_bool,
        Fintype.prod_bool, hq00, hq01, hq10, hq11]
      simp only [det_scalar, h10, hB, pow_zero, pow_one, map_one, one_mul, mul_one]
      have hlt : ¬ (true < false) := by decide
      simp [modExp, Finset.sum_filter, hft, hlt]
    have hρ : ∀ y', ((extTensor (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)).comp
        (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)
          (relEmb k f (swapBlocks k (fun i j => Fin (B.1 i j)) p)) y' = ((χ₁ ϖ : ℂˣ) : ℂ) • y' := by
      intro y'
      rw [MonoidHom.comp_apply]
      refine (extTensor_detRep_apply u v χ₁ χ₂ (relEmb k f (swapBlocks k (fun i j => Fin (B.1 i j)) p) false)
        (relEmb k f (swapBlocks k (fun i j => Fin (B.1 i j)) p) true) y').trans ?_
      rw [relEmb_apply, relEmb_apply, det_leviEmb, det_leviEmb, Fintype.prod_bool, Fintype.prod_bool,
        hq00, hq01, hq10, hq11]
      simp [det_scalar, h10, hB]
    rw [hδ', Units.val_one, one_smul, MonoidHom.comp_apply]
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [relJac_mk, hρ, hδ, Submodule.Quotient.mk_smul, smul_smul]
    congr 1
    rw [MonoidHom.mul_apply, show (1 - (u : ℂ)) / 2 = -(((u : ℂ) - 1) / 2) by ring, absPow_neg,
      MonoidHom.inv_apply, Units.val_mul, mul_comm]
  exact e1
end GlobalTheory.SmGL
