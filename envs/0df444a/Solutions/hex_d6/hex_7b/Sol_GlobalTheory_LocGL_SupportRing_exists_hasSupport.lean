-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.exists_hasSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:06:13.983073+00:00
-- url     : https://prove2.me/submissions/302c4ffe-a2a8-4a85-8ece-90f670757206

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_LocGL_SupportRing_pos_zero
import Theorems.hex_19.hex_22.Thm_GlobalTheory_LocGL_SupportRing_pos_bas
import Theorems.hex_cb.hex_15.Thm_GlobalTheory_LocGL_SupportRing_Pos_mul
import Theorems.hex_44.hex_13.Thm_GlobalTheory_LocGL_SupportRing_pos_one
import Theorems.hex_1a.hex_38.Thm_GlobalTheory_LocGL_SupportRing_pos_of_sub
import Theorems.hex_67.hex_2f.Thm_GlobalTheory_LocGL_SupportRing_pos_mul_sub
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_LocGL_SupportRing_pc_zero
import Theorems.hex_29.hex_a4.Thm_GlobalTheory_LocGL_SupportRing_pc_add
import Theorems.hex_8c.hex_3d.Thm_GlobalTheory_LocGL_SupportRing_pos_pc_sub
import Theorems.hex_da.hex_a1.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_coef_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_80.hex_fd.Thm_GlobalTheory_LocGL_HasSupport_isCusp
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_LocGL_hasSupport_of_isSubquotient
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_SmGL_Segment_isCusp_term
import Theorems.hex_78.hex_12.Thm_GlobalTheory_SmGL_Segment_sum_term_fst
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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


attribute [local simp] GlobalTheory.LocGL.SupportRing.pc_zero

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) (x : IrrGL k) :
    ∃ s, HasSupport x.rep s := by
  obtain ⟨Z, Ψ, hS, hΨ, hX⟩ := hZ k
  let Q : MvPolynomial (Segment k) ℤ → Prop := fun p =>
    Pos Ψ p ∧ ∃ s : Multiset (IrrGL k), (∀ y ∈ s, y.IsCusp) ∧ Pos Ψ (pc Ψ s - p)
  have q1 : Q 1 := ⟨pos_one hΨ, 0, by simp, by simpa using pos_zero⟩
  have qm : ∀ p q, Q p → Q q → Q (p * q) := by
    rintro p q ⟨a1, s, a2, a3⟩ ⟨b1, t, b2, b3⟩
    refine ⟨a1.mul hΨ b1, s + t, fun y hy => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hy with h | h
      · exact a2 y h
      · exact b2 y h
    · rw [pc_add]
      exact pos_mul_sub hΨ a1 (pos_of_sub b1 b3) a3 b3
  have qX : ∀ Δ, Q (MvPolynomial.X Δ) := fun Δ => by
    have hd : ∑ a, (Δ.term a).1 = Δ.len * Δ.d := Δ.sum_term_fst
    let σ := Δ.start.rep
    have hσ : σ.cl = Δ.start := Δ.start.cl_rep
    let e := stdBlocks (fun a => (Δ.term a).1) hd
    obtain ⟨φ, hφ⟩ := ((hS Δ σ hσ e (Z Δ).rep).1).1 (Z Δ).cl_rep
    have h1 : IsSubquotient (Z Δ).rep.ρ (prodIrr Δ.term hd) :=
      (IsSubquotient.of_injective φ hφ).trans
        (.of_injective (segProdEquiv Δ hd).toIntertwiningMap (segProdEquiv Δ hd).toLinearEquiv.injective)
    have h2 : HasSupport (Z Δ).rep.ρ Δ.ms := hasSupport_of_isSubquotient (Z Δ).rep.irr Δ.isCusp_term h1
    have h3 := pos_pc_sub (Ψ := Ψ) hΨ h2 (Z Δ).rep.smooth (Z Δ).rep.irr
    have h4 : bas Ψ (IrrGL.of (Z Δ).rep.ρ (Z Δ).rep.smooth (Z Δ).rep.irr) = MvPolynomial.X Δ := by
      rw [← hX Δ, bas]
      exact congrArg (fun y => Ψ (Finsupp.single y 1)) (congrArg (Sigma.mk _) (Z Δ).cl_rep)
    rw [h4] at h3
    exact ⟨h4 ▸ pos_bas _, Δ.ms, fun y hy => (h2.isCusp hy), h3⟩
  have qp : ∀ Δ (n : ℕ), Q (MvPolynomial.X Δ ^ n) := fun Δ n => by
    induction n with
    | zero => simpa using q1
    | succ n ih => rw [pow_succ]; exact qm _ _ ih (qX Δ)
  have qmon : ∀ m : Segment k →₀ ℕ, Q (MvPolynomial.monomial m 1) := fun m => by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_induction _ Q qm q1 fun Δ _ => qp Δ _
  set P := Ψ (Finsupp.single x 1) with hP
  have h1 : ∃ m, Ψ.symm (MvPolynomial.monomial m 1) x ≠ 0 := by
    by_contra hne
    push_neg at hne
    have h2 : Finsupp.single x (1 : ℤ) = Ψ.symm P := (Ψ.symm_apply_apply _).symm
    have h3 : Ψ.symm P x = 0 := by
      rw [MvPolynomial.as_sum P, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h4 : MvPolynomial.monomial m (MvPolynomial.coeff m P) =
          (MvPolynomial.coeff m P) • MvPolynomial.monomial m (1 : ℤ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h4, map_zsmul, Finsupp.smul_apply, hne m, smul_zero]
    rw [← h2, Finsupp.single_eq_same] at h3
    exact one_ne_zero h3
  obtain ⟨m, hm⟩ := h1
  obtain ⟨a1, s, a2, a3⟩ := qmon m
  refine ⟨s, hasSupport_of_coef_ne hΨ a2 x.2.rep.smooth x.2.rep.irr ?_⟩
  have h5 := a3 x
  have h6 := a1 x
  rw [map_sub, Finsupp.sub_apply] at h5
  rw [show IrrGL.of x.rep x.2.rep.smooth x.2.rep.irr = x from IrrGL.of_rep x]
  omega
end GlobalTheory.LocGL.SupportRing
