-- Prove2me | solution 1 for PositivityTheory.ThKF.absUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:03.939484+00:00
-- url     : https://prove2.me/submissions/18187bf0-fad6-4460-8bc9-9fed223e262e

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Theorems.hex_5c.hex_25.Thm_PositivityTheory_ThKF_rad_of_zero
import Theorems.hex_3f.hex_72.Thm_PositivityTheory_ThKF_mkR_surj
import Theorems.hex_74.hex_73.Thm_PositivityTheory_ThKF_mkR_eq_zero
import Theorems.hex_27.hex_00.Thm_PositivityTheory_ThKF_ex_form
import Theorems.hex_f0.hex_24.Thm_PositivityTheory_ThKF_ex_desc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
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
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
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
import Theorems.hex_83.hex_fd.Thm_PositivityTheory_ThKF_Abs_eq_bot
import Theorems.hex_7f.hex_1a.Thm_PositivityTheory_ThKF_Abs_exists_e
import Theorems.hex_67.hex_ff.Thm_PositivityTheory_ThKF_Abs_span_orbit_stab
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
namespace PositivityTheory.ThKF
theorem _root_.solution : AbsUnit := by
  intro Q _ _ β 𝒪 A₀ hs hp h0 hadj hadm N hN huniq
  classical
  obtain ⟨b, hb⟩ := ex_form β hs
  have sj := mkR_surj β
  let c : InnerProductSpace.Core ℂ (QR β) :=
    { inner := b
      conj_inner_symm := fun x y => by obtain ⟨x, rfl⟩ := sj x; obtain ⟨y, rfl⟩ := sj y; rw [hb, hb]; exact (hs x y).symm
      re_inner_nonneg := fun x => by obtain ⟨x, rfl⟩ := sj x; rw [hb]; exact hp x
      add_left := fun x y z => by
        obtain ⟨x, rfl⟩ := sj x; obtain ⟨y, rfl⟩ := sj y; obtain ⟨z, rfl⟩ := sj z
        rw [← map_add, hb, hb, hb]; simp
      smul_left := fun x y r => by
        obtain ⟨x, rfl⟩ := sj x; obtain ⟨y, rfl⟩ := sj y
        rw [← map_smul, hb, hb]; simp
      definite := fun x hx => by
        obtain ⟨x, rfl⟩ := sj x
        rw [hb] at hx
        exact (mkR_eq_zero β).2 (rad_of_zero β hs hp hx) }
  letI : NormedAddCommGroup (QR β) := c.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (QR β) := InnerProductSpace.ofCore c.toCore
  have hin : ∀ x y, ⟪mkR β x, mkR β y⟫_ℂ = β x y := hb
  have hrad : ∀ A ∈ 𝒪, ∀ x, β x = 0 → β (A x) = 0 := fun A hA x hx => by
    obtain ⟨A', -, c, h⟩ := hadj A hA
    ext y; simp [h, hx]
  have hA₀ : ∀ x ∈ A₀, mkR β x = 0 := fun x hx => (mkR_eq_zero β).2 (rad_of_zero β hs hp (h0 x hx))
  let St : Submodule ℂ (QR β) → Prop := fun S => ∀ A ∈ 𝒪, ∀ x, mkR β x ∈ S → mkR β (A x) ∈ S
  have hproj : Proj St := by
    intro u
    obtain ⟨f, rfl⟩ := sj u
    obtain ⟨K, _, κ, hκ, hiso, hfin, hhom⟩ := hadm f
    choose D hD using fun k => ex_desc β (κ k) (hrad _ (hκ k))
    let κ' : K →* Module.End ℂ (QR β) :=
      { toFun := D
        map_one' := LinearMap.ext fun u => by obtain ⟨x, rfl⟩ := sj u; simp [hD]
        map_mul' := fun k k' => LinearMap.ext fun u => by obtain ⟨x, rfl⟩ := sj u; simp [hD] }
    have hκ' : ∀ k x, κ' k (mkR β x) = mkR β (κ k x) := hD
    have hi : ∀ k x y, ⟪κ' k x, κ' k y⟫_ℂ = ⟪x, y⟫_ℂ := fun k x y => by
      obtain ⟨x, rfl⟩ := sj x; obtain ⟨y, rfl⟩ := sj y; rw [hκ', hκ', hin, hin, hiso]
    have hf : ∀ u, FiniteDimensional ℂ (orb κ' u) := fun u => by
      obtain ⟨x, rfl⟩ := sj u
      obtain ⟨t, ht⟩ := hfin x
      refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (t : Set Q)).map (mkR β)) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (ht k)
      exact ⟨y, hy, by show _ = κ' k _; rw [hκ', ← e, map_add, hA₀ z hz, add_zero]⟩
    have := hf (mkR β f)
    let W := orb κ' (mkR β f)
    let bs : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
    let r : K → Module.End ℂ W := fun k => (κ' k).restrict (span_orbit_stab κ' (mkR β f) k)
    let ρ : K →* Module.End ℂ (Fin (Module.finrank ℂ W) → ℂ) :=
      { toFun := fun k => bs.toLinearMap ∘ₗ r k ∘ₗ bs.symm.toLinearMap
        map_one' := LinearMap.ext fun y => by
          have : r 1 (bs.symm y) = bs.symm y := Subtype.ext (by show κ' 1 _ = _; simp)
          simp [this]
        map_mul' := fun k k' => LinearMap.ext fun y => by
          have : r (k * k') (bs.symm y) = r k (r k' (bs.symm y)) := Subtype.ext (by show κ' (k * k') _ = κ' k (κ' k' _); simp)
          simp [this] }
    obtain ⟨t, ht⟩ := hhom _ ρ fun hfix k => LinearMap.ext fun y => by
      have h1 : ∀ w ∈ W, κ' k w = w := fun w hw => by
        induction hw using Submodule.span_induction with
        | mem y h => obtain ⟨k', rfl⟩ := h; simp only [hκ', hfix]
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb]
        | smul c a _ ha => rw [map_smul, ha]
      have : r k (bs.symm y) = bs.symm y := Subtype.ext (h1 _ (bs.symm y).2)
      show bs (r k (bs.symm y)) = y
      simp [this]
    have hH : FiniteDimensional ℂ (homs κ' W) := by
      let j : homs κ' W →ₗ[ℂ] Submodule.span ℂ (t : Set (Q →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ))) :=
        { toFun := fun L => ⟨bs.toLinearMap ∘ₗ (L.1.codRestrict W L.2.1) ∘ₗ mkR β, ht _
            (fun x hx => by simp [hA₀ x hx]) fun k x => by
              show bs _ = bs (r k (bs.symm (bs _)))
              rw [bs.symm_apply_apply]
              exact congrArg bs (Subtype.ext (by show L.1 (mkR β (κ k x)) = κ' k (L.1 (mkR β x)); rw [← hκ', L.2.2]))⟩
          map_add' := fun a b => Subtype.ext (LinearMap.ext fun x => bs.map_add ⟨_, a.2.1 _⟩ ⟨_, b.2.1 _⟩)
          map_smul' := fun c a => Subtype.ext (LinearMap.ext fun x => bs.map_smul c ⟨_, a.2.1 _⟩) }
      refine Module.Finite.of_injective j ((injective_iff_map_eq_zero j).2 fun L hL => Subtype.ext (LinearMap.ext fun u => ?_))
      obtain ⟨x, rfl⟩ := sj u
      have h1 : bs ⟨L.1 (mkR β x), L.2.1 _⟩ = 0 := LinearMap.congr_fun (congrArg Subtype.val hL) x
      exact congrArg Subtype.val (bs.map_eq_zero_iff.1 h1)
    obtain ⟨Z, Z', h1, h2, h3, h4⟩ := exists_e κ' hi hf _ hH
    refine ⟨Z, Z', h1, h2, h3, fun S hS => h4 S fun k y hy => ?_⟩
    obtain ⟨x, rfl⟩ := sj y
    rw [hκ']
    exact hS _ (hκ k) x hy
  have hbot := eq_bot hproj (fun s hs A hA x hx => Submodule.mem_sInf.2 fun S hS => hs S hS A hA x (Submodule.mem_sInf.1 hx S hS))
    (fun S hS A hA x hx => by
      obtain ⟨A', hA', c, h⟩ := hadj A hA
      rw [Submodule.mem_orthogonal']
      intro u hu
      obtain ⟨y, rfl⟩ := sj u
      rw [hin, h, ← hin, (Submodule.mem_orthogonal' _ _).1 hx _ (hS A' hA' y hu), mul_zero])
    (N.map (mkR β)) (fun A hA x hx => by
      obtain ⟨y, hy, e⟩ := hx
      refine ⟨A y, hN.prop.1.2 A hA y hy, ?_⟩
      rw [← sub_eq_zero, ← map_sub, ← map_sub, mkR_eq_zero]
      exact hrad A hA _ ((mkR_eq_zero β).1 (by rw [map_sub, e, sub_self])))
    fun M hM => by
      have : M.comap (mkR β) = N := huniq _ ⟨⟨⟨fun x hx => by simp [hA₀ x hx], fun A hA x hx => hM.prop.1 A hA x hx⟩,
        fun ht => hM.prop.2 (eq_top_iff.2 fun u _ => by obtain ⟨x, rfl⟩ := sj u; exact (ht ▸ Submodule.mem_top : x ∈ M.comap (mkR β)))⟩,
        fun P hP hle => by
          have hk : ∀ x y, y ∈ P → mkR β y = mkR β x → x ∈ P := fun x y hy e => by
            have : x - y ∈ P := hle (show mkR β (x - y) ∈ M by rw [map_sub, e, sub_self]; exact M.zero_mem)
            simpa using P.add_mem this hy
          have h1 : P.map (mkR β) ≤ M := hM.le_of_ge ⟨fun A hA x ⟨y, hy, e⟩ => ⟨A x, hP.1.2 A hA x (hk x y hy e), rfl⟩,
            fun ht => hP.2 (eq_top_iff.2 fun x _ => by
              obtain ⟨y, hy, e⟩ : mkR β x ∈ P.map (mkR β) := ht ▸ Submodule.mem_top
              exact hk x y hy e)⟩ fun u hu => by obtain ⟨x, rfl⟩ := sj u; exact ⟨x, hle hu, rfl⟩
          exact fun x hx => h1 ⟨x, hx, rfl⟩⟩
      rw [← this]
      exact Submodule.map_comap_le _ _
  intro x hx
  have : mkR β x = 0 := (Submodule.eq_bot_iff _).1 hbot _ ⟨x, hx, rfl⟩
  simp [(mkR_eq_zero β).1 this]
end PositivityTheory.ThKF
