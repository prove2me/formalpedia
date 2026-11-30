-- Prove2me | solution 1 for P2M_GlobalTheory_ScalLeft_aeval_jac__scalar_eq_zero_5717b29e6fbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:41.45469+00:00
-- url     : https://prove2.me/submissions/1ea8885a-d461-421d-ab37-eaec5cee0ea1

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
import Theorems.hex_34.hex_ad.Thm_GlobalTheory_ScalLeft_aeval_prod_eq_zero_of_steps
import Theorems.hex_e9.hex_40.Thm_GlobalTheory_ScalLeft_cell_scalar_fst
import Theorems.hex_fd.hex_f6.Thm_GlobalTheory_ScalLeft_cell_scalar_snd
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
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
open GlobalTheory GlobalTheory.ScalLeft
set_option maxHeartbeats 1000000
namespace GlobalTheory.ScalLeft
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (m : Type) [Fintype m] [DecidableEq m] (e : Fin 1 ⊕ m ≃ Fin (u + v)) (ϖ : kˣ), Polynomial.aeval (jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) ((Polynomial.X - Polynomial.C (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ)) * (Polynomial.X - Polynomial.C (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ))) = 0 := by
  intro k _ _ _ _ hG χ₁ χ₂ hχ₁ hχ₂ u v m _ _ e ϖ
  let c₁ : ℂ := (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ)
  let c₂ : ℂ := (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ)
  have hcont : Continuous (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom := by
    show Continuous fun g : Levi k (Two (Fin u) (Fin v)) => ((g false : GL (Fin u) k), (g true : GL (Fin v) k))
    exact (continuous_apply false).prodMk (continuous_apply true)
  have hsm : IsSmooth ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom) :=
    isSmooth_comp (isSmooth_extTensor ((isSmooth_ofChar_iff _).2 hχ₁.detChar)
      ((isSmooth_ofChar_iff _).2 hχ₂.detChar)) _ hcont
  obtain ⟨N, b, hb⟩ := hG k Bool Bool (Fin (u + v)) (Two (Fin u) (Fin v)) (Two (Fin 1) m)
    (two (stdSum rfl)) (two e)
  refine Exists.elim (hb (ℂ ⊗[ℂ] ℂ) ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom) hsm) fun S hS => ?_
  have h0 := hS.2.1
  have hN := hS.2.2.1
  have hstep := hS.2.2.2
  haveI := Fintype.ofFinite (SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m))
  let cc : SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m) → ℂ := fun b' =>
    if b'.1 false false = 1 then c₁ else c₂
  let z : Levi k (Two (Fin 1) m) := leviTwo k (Fin 1) m (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)
  have col : ∀ b' : SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m),
      b'.1 true false + b'.1 false false = 1 := by
    intro b'
    have := b'.2.2 false
    rw [Fintype.sum_bool] at this
    exact this.trans (Fintype.card_fin 1)
  have hcell : ∀ (b' : SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m))
      (f : ∀ i, (Σ j, Fin (b'.1 i j)) ≃ Two (Fin u) (Fin v) i)
      (g : ∀ j, (Σ i, Fin (b'.1 i j)) ≃ Two (Fin 1) m j) x,
      cellFunctor f g ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom) z x = cc b' • x := by
    intro b' f g x
    by_cases h : b'.1 false false = 1
    · simp only [cc, if_pos h]
      exact cell_scalar_fst χ₁ χ₂ u v m b' f g ϖ h x
    · simp only [cc, if_neg h]
      have h' : b'.1 true false = 1 := by have := col b'; omega
      exact cell_scalar_snd χ₁ χ₂ u v m b' f g ϖ h' x
  have hkill := aeval_prod_eq_zero_of_steps (jac (two e) (parInd (two (stdSum rfl)) ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom))) z S h0 hN
    (fun t => cc (b t)) fun t => ⟨_, _, _, _, hstep t (b t).nonempty_rows.some (b t).nonempty_cols.some,
      hcell _ _ _⟩
  have hinj : Function.Injective fun b' : SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m) =>
      decide (b'.1 false false = 1) := by
    intro b₁ b₂ h
    have r₁ : ∀ i, b₁.1 i true + b₁.1 i false = Fintype.card (Two (Fin u) (Fin v) i) := fun i => by
      have := b₁.2.1 i; rwa [Fintype.sum_bool] at this
    have r₂ : ∀ i, b₂.1 i true + b₂.1 i false = Fintype.card (Two (Fin u) (Fin v) i) := fun i => by
      have := b₂.2.1 i; rwa [Fintype.sum_bool] at this
    have c1 := col b₁
    have c2 := col b₂
    have h00 : b₁.1 false false = b₂.1 false false := by
      simp only [decide_eq_decide] at h
      omega
    have h10 : b₁.1 true false = b₂.1 true false := by omega
    apply Subtype.ext
    funext i j
    cases j
    · cases i
      · exact h00
      · exact h10
    · have := r₁ i
      have := r₂ i
      cases i
      · omega
      · omega
  have hdvd : ∏ t, (Polynomial.X - Polynomial.C (cc (b t))) ∣
      (Polynomial.X - Polynomial.C c₁) * (Polynomial.X - Polynomial.C c₂) := by
    let Q : Bool → Polynomial ℂ := fun x => if x then Polynomial.X - Polynomial.C c₁
      else Polynomial.X - Polynomial.C c₂
    have e1 : ∏ t, (Polynomial.X - Polynomial.C (cc (b t))) =
        ∏ b' : SizeMatrix (Two (Fin u) (Fin v)) (Two (Fin 1) m), Q (decide (b'.1 false false = 1)) := by
      refine Fintype.prod_equiv b _ _ fun t => ?_
      by_cases h : (b t).1 false false = 1 <;> simp [Q, cc, h]
    rw [e1, ← Finset.prod_image (f := Q) (fun x _ y _ hxy => hinj hxy)]
    refine (Finset.prod_dvd_prod_of_subset _ Finset.univ Q (Finset.subset_univ _)).trans ?_
    rw [Fintype.prod_bool]
    exact dvd_rfl
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hkill
end GlobalTheory.ScalLeft
