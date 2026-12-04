-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.exists_dual_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:35:17.394985+00:00
-- url     : https://prove2.me/submissions/a63ee304-3262-4260-ae68-24b9be9ac6d7

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_29.hex_9b.Thm_GlobalTheory_DiagLiftFix_exists_char_sep
import Theorems.hex_63.hex_f1.Thm_GlobalTheory_DiagLiftFix_eq_top_of_sep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_4d.hex_0e.Thm_GlobalTheory_PlaceModel_IsBichar_nsmul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_78.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_eq_zero_iff
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution {G : Type} [AddCommGroup G] {χ : G → G → ℂ} (h : GlobalTheory.PlaceModel.IsBichar χ)
    {X Y L₀ L₀' L : AddSubgroup G} (hL₀' : L₀' ≤ Y) (hLL' : ∀ u ∈ L₀, ∀ y ∈ L₀', χ u y = 1)
    (hX : ∀ x ∈ X, (∀ y ∈ L₀', χ x y = 1) → x ∈ L₀)
    (dX : ∀ k : ℕ, 0 < k → ∀ x ∈ X, ∃ x' ∈ X, k • x' = x) (dY : ∀ k : ℕ, 0 < k → ∀ y ∈ Y, ∃ y' ∈ Y, k • y' = y)
    (tf : ∀ k : ℕ, 0 < k → Function.Injective fun t : G => k • t)
    (hfin : ∀ k : ℕ, 0 < k → ∃ R : Set G, R.Finite ∧ ∀ t ∈ L₀, ∃ r ∈ R, ∃ u ∈ L₀, t = r + k • u)
    (hL : L ≤ X) {M : ℕ} (hM : 0 < M) (h1 : ∀ u ∈ L, M • u ∈ L₀) (h2 : ∀ u ∈ L₀, M • u ∈ L)
    {x : G} (hx : x ∈ X) (hxM : M • x ∈ L₀) (hxL : x ∉ L) :
    ∃ y ∈ Y, (∀ u ∈ L, χ u y = 1) ∧ χ x y ≠ 1 := by
  classical

  obtain ⟨W, memW⟩ : ∃ W : AddSubgroup G, ∀ u, u ∈ W ↔ u ∈ X ∧ M • u ∈ L₀ :=
    ⟨X ⊓ L₀.comap (nsmulAddMonoidHom M), fun u => by simp⟩
  obtain ⟨N, memN⟩ : ∃ N : AddSubgroup W, ∀ u : W, u ∈ N ↔ ∃ v ∈ L₀, M • v = (u : G) :=
    ⟨(L₀.map (nsmulAddMonoidHom M)).addSubgroupOf W, fun u => by simp [AddSubgroup.mem_addSubgroupOf]⟩
  obtain ⟨R, hRf, hR⟩ := hfin (M * M) (Nat.mul_pos hM hM)
  have key : ∀ u : W, ∃ r ∈ R, ∃ v ∈ L₀, M • (u : G) = r + (M * M) • v := fun u =>
    hR _ ((memW u).1 u.2).2
  have sameR : ∀ (u u' : W) (r v v' : G), v ∈ L₀ → v' ∈ L₀ → M • (u : G) = r + (M * M) • v →
      M • (u' : G) = r + (M * M) • v' → (QuotientAddGroup.mk u : W ⧸ N) = QuotientAddGroup.mk u' := by
    intro u u' r v v' hv hv' e e'
    rw [QuotientAddGroup.eq, memN]
    refine ⟨v' - v, L₀.sub_mem hv' hv, tf M hM ?_⟩
    show M • M • (v' - v) = M • (-(u : G) + (u' : G))
    rw [smul_add, smul_neg, e, e', ← mul_smul, smul_sub]
    abel
  haveI : Finite (W ⧸ N) := by
    haveI : Finite R := hRf.to_subtype
    let g : R → W ⧸ N := fun r =>
      if h : ∃ u : W, ∃ v ∈ L₀, M • (u : G) = (r : G) + (M * M) • v then QuotientAddGroup.mk h.choose else 0
    refine Finite.of_surjective g fun q => ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r, hr, v, hv, e⟩ := key u
    have hex : ∃ u : W, ∃ v ∈ L₀, M • (u : G) = ((⟨r, hr⟩ : R) : G) + (M * M) • v := ⟨u, v, hv, e⟩
    refine ⟨⟨r, hr⟩, ?_⟩
    dsimp only [g]
    rw [dif_pos hex]
    obtain ⟨v', hv', e'⟩ := hex.choose_spec
    exact sameR _ _ r v' v hv' hv e' e

  have hφ : ∀ y : G, M • y ∈ L₀' → ∃ φ : AddChar (W ⧸ N) ℂ, ∀ u : W, φ (QuotientAddGroup.mk u) = χ u y := by
    intro y hy
    let f : W →+ Additive ℂ :=
      { toFun := fun u => Additive.ofMul (χ u y)
        map_zero' := congrArg Additive.ofMul (h.zero_left y)
        map_add' := fun a b => congrArg Additive.ofMul (h.left a b y) }
    have hNk : N ≤ f.ker := by
      intro u hu
      obtain ⟨v, hv, e⟩ := (memN u).1 hu
      rw [AddMonoidHom.mem_ker]
      show Additive.ofMul (χ (u : G) y) = 0
      rw [← e, h.nsmul]
      exact congrArg Additive.ofMul (hLL' v hv _ hy)
    exact ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N f hNk), fun u => rfl⟩

  have inv_eq : ∀ (u y : G), χ (-u) y = χ u (-y) := by
    intro u y
    have h1 := h.neg_mul u y
    have h2 : χ u (-y) * χ u y = 1 := by rw [← h.right, neg_add_cancel, h.zero_right]
    have hc : χ u y ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ hc (h1.trans h2.symm)
  let K : AddSubgroup (AddChar (W ⧸ N) ℂ) :=
    { carrier := {φ | ∃ y ∈ Y, M • y ∈ L₀' ∧ ∀ u : W, φ (QuotientAddGroup.mk u) = χ u y}
      zero_mem' := ⟨0, Y.zero_mem, by rw [smul_zero]; exact L₀'.zero_mem, fun u => by
        rw [AddChar.zero_apply, h.zero_right]⟩
      add_mem' := by
        rintro φ₁ φ₂ ⟨y₁, hy₁, hm₁, e₁⟩ ⟨y₂, hy₂, hm₂, e₂⟩
        refine ⟨y₁ + y₂, Y.add_mem hy₁ hy₂, by rw [smul_add]; exact L₀'.add_mem hm₁ hm₂, fun u => ?_⟩
        rw [AddChar.add_apply, e₁, e₂, h.right]
      neg_mem' := by
        rintro φ ⟨y, hy, hm, e⟩
        refine ⟨-y, Y.neg_mem hy, by rw [smul_neg]; exact L₀'.neg_mem hm, fun u => ?_⟩
        rw [AddChar.neg_apply, ← QuotientAddGroup.mk_neg, e]
        exact inv_eq u y }
  have hK : K = ⊤ := by
    refine eq_top_of_sep K fun q hq => ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨v, hvX, hv⟩ := dX M hM u ((memW u).1 u.2).1
    have hvL : v ∈ L₀ := by
      refine hX v hvX fun y'' hy'' => ?_
      obtain ⟨y, hyY, hy⟩ := dY M hM y'' (hL₀' hy'')
      obtain ⟨φ, hφu⟩ := hφ y (hy ▸ hy'')
      have hφK : φ ∈ K := ⟨y, hyY, hy ▸ hy'', hφu⟩
      rw [← hy, ← h.nsmul, hv, ← hφu]
      exact hq φ hφK
    exact (QuotientAddGroup.eq_zero_iff u).2 ((memN u).2 ⟨v, hvL, hv⟩)

  have hxW : x ∈ W := (memW x).2 ⟨hx, hxM⟩
  let Lb : AddSubgroup (W ⧸ N) := (L.addSubgroupOf W).map (QuotientAddGroup.mk' N)
  have hxb : (QuotientAddGroup.mk (⟨x, hxW⟩ : W) : W ⧸ N) ∉ Lb := by
    rintro ⟨l, hl, hlx⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, memN] at hlx
    obtain ⟨v, hv, e⟩ := hlx
    apply hxL
    have hx' : x = (l : G) + M • v := by
      rw [e]
      show x = (l : G) + (-(l : G) + x)
      abel
    rw [hx']
    exact L.add_mem (AddSubgroup.mem_addSubgroupOf.1 hl) (h2 v hv)
  obtain ⟨ψ, hψL, hψx⟩ := exists_char_sep Lb hxb
  have hψK : ψ ∈ K := hK ▸ AddSubgroup.mem_top ψ
  obtain ⟨y, hyY, -, hψ⟩ := hψK
  refine ⟨y, hyY, fun u hu => ?_, ?_⟩
  · have huW : u ∈ W := (memW u).2 ⟨hL hu, h1 u hu⟩
    rw [← hψ ⟨u, huW⟩]
    exact hψL _ ⟨⟨u, huW⟩, AddSubgroup.mem_addSubgroupOf.2 hu, rfl⟩
  · rw [← hψ ⟨x, hxW⟩]
    exact hψx
end GlobalTheory.DiagLiftFix
