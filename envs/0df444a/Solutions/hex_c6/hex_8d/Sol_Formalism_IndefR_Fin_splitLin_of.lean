-- Prove2me | solution 1 for Formalism.IndefR.Fin.splitLin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:19.610287+00:00
-- url     : https://prove2.me/submissions/fd4308b8-28ac-46ee-8c8e-13f2eaed7085

import Definitions.hex_68.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLem
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_c4.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
import Theorems.hex_87.hex_f0.Thm_P2M_Formalism_IndefR_Fin_facts_at_e__4562ef9b9ae2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_dc.hex_59.Thm_Formalism_IndefR_Eqv_actO_actO_inv
import Theorems.hex_51.hex_67.Thm_Formalism_IndefR_Eqv_actO_inv_actO
import Theorems.hex_19.hex_91.Thm_Formalism_IndefR_Eqv_symplO_actO
import Theorems.hex_ba.hex_ae.Thm_Formalism_IndefR_Eqv_thetaO_add
import Theorems.hex_57.hex_06.Thm_Formalism_IndefR_Eqv_thetaO_smul
import Theorems.hex_25.hex_3b.Thm_Formalism_IndefR_Fin_Four_IsInv_add
import Theorems.hex_c8.hex_02.Thm_Formalism_IndefR_Fin_Four_IsInv_congr
import Theorems.hex_83.hex_d4.Thm_Formalism_IndefR_Fin_Four_IsSB_add
import Theorems.hex_e1.hex_cb.Thm_Formalism_IndefR_Fin_Four_IsSB_modul
import Theorems.hex_ea.hex_11.Thm_Formalism_IndefR_Fin_Four_IsSB_smul
import Theorems.hex_c5.hex_79.Thm_Formalism_IndefR_Fin_Four_IsSB_trans
import Theorems.hex_2e.hex_48.Thm_Formalism_IndefR_Fin_Four_isSB_ind
import Theorems.hex_25.hex_81.Thm_Formalism_IndefR_Fin_actO_fix
import Theorems.hex_ab.hex_97.Thm_Formalism_IndefR_Fin_chalf_sub_of
import Theorems.hex_b2.hex_17.Thm_Formalism_IndefR_Fin_evalYZero_zero
import Theorems.hex_6b.hex_be.Thm_Formalism_IndefR_Fin_exists_invForm
import Theorems.hex_57.hex_d9.Thm_Formalism_IndefR_Fin_halfInd_add
import Theorems.hex_39.hex_5c.Thm_Formalism_IndefR_Fin_half_sub_of
import Theorems.hex_55.hex_a4.Thm_Formalism_IndefR_Fin_heisL_apply
import Theorems.hex_4b.hex_ae.Thm_Formalism_IndefR_Fin_isHalf_actO_fp
import Theorems.hex_65.hex_8e.Thm_Formalism_IndefR_Fin_isHalf_actO_iff
import Theorems.hex_98.hex_8a.Thm_Formalism_IndefR_Fin_isSBHalf_iff
import Theorems.hex_6d.hex_a8.Thm_Formalism_IndefR_Fin_placeModelAt_of
import Theorems.hex_ac.hex_41.Thm_Formalism_IndefR_Fin_sb_comp
import Theorems.hex_dd.hex_dc.Thm_Formalism_IndefR_Fin_suppAt_inv_fp
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical
namespace Formalism.IndefR.Fin
theorem _root_.solution (hPD : PlaceLatDual D) (hlev : LatLevel D) : SplitLin D := by
  intro ψ S T χS χT om hω ΛS ΛT hS hT P e he f₀ hf₀ hvac Tm hTm e₁ he₁ h1 g h hg hh x y hx hy
  have hψ := hω.std
  obtain ⟨hΛe₁, hLL₁, hdY₁, hdX₁, hfX₁, hfY₁, -, hoY₁⟩ := facts_at_e₁ hPD hψ S T hS hT he he₁ h1
  obtain ⟨-, hvi, hP⟩ := hPD ψ hψ S T ΛS ΛT hS hT
  obtain ⟨hd2, -, -, -⟩ := hP P e he
  obtain ⟨Tc, -, huniq, htheta, -⟩ :=
    placeModelAt_of hPD ψ hψ S T ΛS ΛT hS hT P e he f₀ hf₀ hvac e (Or.inl rfl)
  have hthm : ∀ Φ, IsSBHalf e (latAll S T ΛS ΛT) Φ → IsThetaFunO ψ S T (Tm Φ) := fun Φ hΦ => by
    rw [huniq Tm hTm Φ hΦ]; exact htheta Φ hΦ
  obtain ⟨r, hr, hsplit⟩ := hω.om_split e₁ he₁ g h hg hh x y hx hy
  set c : ℂ := (r : ℂ) * (splitFacO χS χT x y : ℂ) with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero _)
  obtain ⟨k₁, hk₁, h₁⟩ := hvi e₁ he₁ g h hg hh
  obtain ⟨k₂, hk₂, h₂⟩ := hvi e₁ he₁ g⁻¹ h⁻¹ (suppAt_inv_fp hg) (suppAt_inv_fp hh)
  have h₁' : ∀ t ∈ latAll S T ΛS ΛT, k₁ • actO S T g⁻¹⁻¹ h⁻¹⁻¹ t ∈ latAll S T ΛS ΛT := by
    simpa only [inv_inv] using h₁
  have hSBp : ∀ Φ, IsSBHalf e (latAll S T ΛS ΛT) Φ →
      IsSBHalf e (latAll S T ΛS ΛT) (fun t => Φ (actO S T g h t)) :=
    fun Φ hΦ => sb_comp S T g h hk₁ h₁ hk₂ h₂ hΦ
  have hSBq : ∀ Φ, IsSBHalf e (latAll S T ΛS ΛT) Φ →
      IsSBHalf e (latAll S T ΛS ΛT) (fun t => Φ (actO S T g⁻¹ h⁻¹ t)) :=
    fun Φ hΦ => sb_comp S T g⁻¹ h⁻¹ hk₂ h₂ hk₁ h₁' hΦ
  have hindSB : IsSBHalf e (latAll S T ΛS ΛT) (halfInd e (latAll S T ΛS ΛT)) :=
    (isSBHalf_iff S T).2 Four.isSB_ind
  have hf₀T : Tm (halfInd e (latAll S T ΛS ΛT)) = f₀ := by
    have := hTm.vac
    rwa [one_smul] at this

  have hG := hSBp _ hindSB
  have hG₁ := hthm _ hG
  have hw : om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) = c • f₀ := by
    by_contra hne
    have hw0 : om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) - c • f₀ ≠ 0 :=
      sub_ne_zero.2 hne
    have hwθ : IsThetaFunO ψ S T (om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) -
        c • f₀) := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact Formalism.IndefR.Eqv.thetaO_add (hω.om_pres _ _ hG₁) (Formalism.IndefR.Eqv.thetaO_smul _ hf₀)

    have hfixG : ∀ u ∈ latAll S T ΛS ΛT, (IsHalf e₁ u ∨ IsHalf (cA D e₁) u) →
        heisO ψ S T (actO S T g⁻¹ h⁻¹ u) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) =
          Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t)) := by
      intro u hu hue
      rcases hue with hue | hue
      · have hqu : IsHalf e (actO S T g⁻¹ h⁻¹ u) := isHalf_actO_fp S T _ _ (half_sub_of S T h1 hue)
        rw [← hTm.trans _ hG _ hqu]
        congr 1
        funext t
        rw [Formalism.IndefR.Eqv.actO_add, Formalism.IndefR.Eqv.actO_inv_actO, halfInd_add S T hu (half_sub_of S T h1 hue)]
      · have hqu : IsHalf (cA D e) (actO S T g⁻¹ h⁻¹ u) := isHalf_actO_fp S T _ _ (chalf_sub_of S T h1 hue)
        rw [← hTm.modul _ hG _ hqu]
        congr 1
        funext t
        by_cases hc : actO S T g h t ∈ latAll S T ΛS ΛT ∧ IsHalf e (actO S T g h t)
        · have h1' : symplO S T t (actO S T g⁻¹ h⁻¹ u) = symplO S T (actO S T g h t) u := by
            rw [← Formalism.IndefR.Eqv.symplO_actO S T g h t (actO S T g⁻¹ h⁻¹ u), Formalism.IndefR.Eqv.actO_inv_actO]
          rw [h1', (hd2 u (chalf_sub_of S T h1 hue)).2 hu _ hc.1 hc.2, one_mul]
        · have : halfInd e (latAll S T ΛS ΛT) (actO S T g h t) = 0 := by unfold halfInd; rw [if_neg hc]
          rw [this, mul_zero]
    have hfix : ∀ u ∈ latAll S T ΛS ΛT, (IsHalf e₁ u ∨ IsHalf (cA D e₁) u) →
        heisO ψ S T u (om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) - c • f₀) =
          om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) - c • f₀ := by
      intro u hu hue
      have e1 := hω.om_heis g h (actO S T g⁻¹ h⁻¹ u) _ hG₁
      rw [Formalism.IndefR.Eqv.actO_inv_actO, hfixG u hu hue] at e1
      have e2 : heisO ψ S T u f₀ = f₀ := hvac u hu (hue.imp (half_sub_of S T h1) (chalf_sub_of S T h1))
      rw [← heisL_apply, map_sub, map_smul, heisL_apply, heisL_apply, ← e1, e2]
    obtain ⟨ℓ, hℓ, hℓw⟩ := exists_invForm ψ S T e₁ he₁.2.1 (latAll S T ΛS ΛT) hLL₁ hdY₁ hfX₁ hfY₁ hoY₁
      (fun f hf => by
        obtain ⟨k, hk, hk'⟩ := hlev ψ hψ S T ΛS ΛT hS hT f hf
        exact ⟨k, hk, fun u hu _ => hk' u hu⟩)
      hwθ (fun u hu hue => hfix u hu (Or.inl hue)) (fun u hu hue => hfix u hu (Or.inr hue)) hw0
    apply hℓw
    have hΨSB : IsSBHalf e (latAll S T ΛS ΛT)
        ((fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t)) - halfInd e (latAll S T ΛS ΛT)) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (halfInd e (latAll S T ΛS ΛT))]
      exact (isSBHalf_iff S T).2 (((isSBHalf_iff S T).1 hG).add (((isSBHalf_iff S T).1 hindSB).smul (-1)))
    have hev := evalYZero_zero S T ψ he₁ h1 (latAll S T ΛS ΛT) hΛe₁ hLL₁ hdX₁ hfY₁ Tm hTm.modul hthm ℓ hℓ hΨSB
      (fun t ht h0 => by
        show halfInd e (latAll S T ΛS ΛT) (actO S T g h t) - halfInd e (latAll S T ΛS ΛT) t = 0
        rw [actO_fix S T he.2 h1 hg hh ht h0, sub_self])
    rw [map_sub, map_sub, hf₀T] at hev
    rw [map_sub, map_smul, hsplit ℓ hℓ _ hG₁, smul_eq_mul, ← mul_sub, hev, mul_zero]

  let Tm' : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ) :=
    c⁻¹ • ((om (g, h)).comp (Tm.comp (Formalism.IndefR.Eqv.pull S T g h)))
  have hTm'ap : ∀ Φ, Tm' Φ = c⁻¹ • om (g, h) (Tm (fun t => Φ (actO S T g h t))) := fun Φ => rfl
  have hTm' : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latAll S T ΛS ΛT) 1 f₀ Tm' := by
    refine ⟨fun Φ hΦ x₀ hx₀ => ?_, fun Φ hΦ y₀ hy₀ => ?_, ?_⟩
    · rw [hTm'ap, hTm'ap]
      have hq : IsHalf e (actO S T g⁻¹ h⁻¹ x₀) := isHalf_actO_fp S T _ _ hx₀
      have e1 : (fun t => Φ (actO S T g h t + x₀)) =
          fun t => Φ (actO S T g h (t + actO S T g⁻¹ h⁻¹ x₀)) := by
        funext t; rw [Formalism.IndefR.Eqv.actO_add, Formalism.IndefR.Eqv.actO_inv_actO]
      show c⁻¹ • om (g, h) (Tm (fun t => Φ (actO S T g h t + x₀))) = _
      rw [e1, hTm.trans _ (hSBp Φ hΦ) _ hq, hω.om_heis g h _ _ (hthm _ (hSBp Φ hΦ)),
        Formalism.IndefR.Eqv.actO_inv_actO, ← heisL_apply, ← heisL_apply, map_smul]
    · rw [hTm'ap, hTm'ap]
      have hq : IsHalf (cA D e) (actO S T g⁻¹ h⁻¹ y₀) := isHalf_actO_fp S T _ _ hy₀
      have e1 : (fun t => ψ (symplO S T (actO S T g h t) y₀) * Φ (actO S T g h t)) =
          fun t => ψ (symplO S T t (actO S T g⁻¹ h⁻¹ y₀)) * Φ (actO S T g h t) := by
        funext t
        rw [← Formalism.IndefR.Eqv.symplO_actO S T g h t (actO S T g⁻¹ h⁻¹ y₀), Formalism.IndefR.Eqv.actO_inv_actO]
      show c⁻¹ • om (g, h) (Tm (fun t => ψ (symplO S T (actO S T g h t) y₀) * Φ (actO S T g h t))) = _
      rw [e1, hTm.modul _ (hSBp Φ hΦ) _ hq, hω.om_heis g h _ _ (hthm _ (hSBp Φ hΦ)),
        Formalism.IndefR.Eqv.actO_inv_actO, ← heisL_apply, ← heisL_apply, map_smul]
    · rw [one_smul, hTm'ap]
      show c⁻¹ • om (g, h) (Tm (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t))) = f₀
      rw [hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨r, hr, fun Φ hΦ => ?_, fun hstab hnorm => ?_⟩
  · have e1 := huniq Tm' hTm' _ (hSBq Φ hΦ)
    have e2 := huniq Tm hTm _ (hSBq Φ hΦ)
    rw [← e2, hTm'ap] at e1
    have e3 : (fun t => (fun t => Φ (actO S T g⁻¹ h⁻¹ t)) (actO S T g h t)) = Φ := by
      funext t; exact congrArg Φ (Formalism.IndefR.Eqv.actO_actO_inv S T g h t)
    rw [e3] at e1
    rw [← e1, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · obtain ⟨μ, 𝓕, ⟨hHaar, hFD, -⟩, hn⟩ := hnorm
    have hindeq : (fun t => halfInd e (latAll S T ΛS ΛT) (actO S T g h t)) = halfInd e (latAll S T ΛS ΛT) := by
      funext t
      unfold halfInd
      by_cases ht : IsHalf e t
      · have h2 := (isHalf_actO_iff S T g h t).2 ht
        simp only [hstab t ht, ht, h2, and_true]
      · have h2 : ¬ IsHalf e (actO S T g h t) := fun h' => ht ((isHalf_actO_iff S T g h t).1 h')
        simp only [ht, h2, and_false, if_false]
    rw [hindeq, hf₀T] at hw
    have hU := hω.om_unit μ 𝓕 hHaar hFD (g, h) f₀ hf₀
    rw [hw] at hU
    have hn' : ∫ w in 𝓕, ‖f₀ w‖ ^ 2 ∂μ = 1 := hn
    have hint : Integrable (fun w => ‖f₀ w‖ ^ 2) (μ.restrict 𝓕) := by
      by_contra hni
      rw [integral_undef hni] at hn'
      exact zero_ne_one hn'
    have hI : ∫⁻ w in 𝓕, ‖f₀ w‖ₑ ^ 2 ∂μ = 1 := by
      have h3 := ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun w => by simp only [Pi.zero_apply]; positivity)
      rw [hn', ENNReal.ofReal_one] at h3
      rw [h3]
      congr 1
      funext w
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    have hsm : (fun w => ‖(c • f₀) w‖ₑ ^ 2) = fun w => ‖c‖ₑ ^ 2 * ‖f₀ w‖ₑ ^ 2 := by
      funext w
      rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
    rw [hsm, lintegral_const_mul' _ _ (by simp), hI, mul_one] at hU
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_eq_one] at hU
    have hcn : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 hU
    have hsf : ‖(splitFacO χS χT x y : ℂ)‖ = 1 := Circle.norm_coe _
    rw [hcdef, norm_mul, hsf, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hcn
    exact hcn
end Formalism.IndefR.Fin
