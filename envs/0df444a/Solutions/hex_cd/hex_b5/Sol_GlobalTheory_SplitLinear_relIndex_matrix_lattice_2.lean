-- Prove2me | solution 2 for GlobalTheory.SplitLinear.relIndex_matrix_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:10:38.354921+00:00
-- url     : https://prove2.me/submissions/5699a517-7e83-4df2-9729-eb7e0cf9307e

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_ac.hex_02.Thm_GlobalTheory_SplitLinear_relIndex_comap_lattice
import Theorems.hex_db.hex_bb.Thm_GlobalTheory_SplitLinear_exists_mul_map
import Theorems.hex_b8.hex_0a.Thm_GlobalTheory_SplitLinear_absV_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_SplitLinear_absV_mul
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_SplitUnif_card_residueField
import Theorems.hex_c0.hex_71.Thm_GlobalTheory_SplitUnif_irreducible_of_valued
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_SplitUnif_mem_max
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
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
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
namespace GlobalTheory.SplitLinear
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : ℕ) (M M' : AddSubgroup (Matrix (Fin b) (Fin a) (Fv F v))), (∀ o ∈ v.adicCompletionIntegers F, ∀ m ∈ M, (o : Fv F v) • m ∈ M) → (∃ N : ℕ, 0 < N ∧ ∀ m ∈ M, ∀ i j, (N : Fv F v) * m i j ∈ v.adicCompletionIntegers F) → (∀ w : Matrix (Fin b) (Fin a) (Fv F v), ∃ N : ℕ, 0 < N ∧ N • w ∈ M) → ∀ (H : Matrix (Fin b) (Fin b) (Fv F v)) (G : Matrix (Fin a) (Fin a) (Fv F v)) (x y : (Fv F v)ˣ), G.det = x → H.det = y → (∀ m ∈ M, H * m * G ∈ M) → (∀ w, w ∈ M' ↔ H * w * G ∈ M) → ((M.relIndex M' : ℕ) : ℝ) = (GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v x ^ b * GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v y ^ a)⁻¹ := by
  intro F _ _ v a b M M' hsm hbd hsp H G x y hG hH hst hM'
  have hq : ∀ n : ℕ, 0 < n → (n : Fv F v) ≠ 0 := by
    intro n hn
    rw [← map_natCast (algebraMap F (Fv F v)) n]
    exact (map_ne_zero (algebraMap F (Fv F v))).2 (Nat.cast_ne_zero.2 hn.ne')

  let MO : Submodule (v.adicCompletionIntegers F) (Matrix (Fin b) (Fin a) (Fv F v)) :=
    { toAddSubmonoid := M.toAddSubmonoid
      smul_mem' := fun c m hm => hsm c c.2 m hm }

  obtain ⟨N0, hN0, hbdN⟩ := hbd
  let φ : (Fin b → Fin a → v.adicCompletionIntegers F) →ₗ[v.adicCompletionIntegers F]
      Matrix (Fin b) (Fin a) (Fv F v) :=
    { toFun := fun c => Matrix.of fun i j => (N0 : Fv F v)⁻¹ * (c i j : Fv F v)
      map_add' := fun c d => by
        ext i j
        simp [mul_add]
      map_smul' := fun r c => by
        ext i j
        simp [Algebra.smul_def]
        ring }
  have hle : MO ≤ LinearMap.range φ := by
    intro m hm
    refine ⟨fun i j => ⟨(N0 : Fv F v) * m i j, hbdN m hm i j⟩, ?_⟩
    ext i j
    simp [φ, inv_mul_cancel_left₀ (hq N0 hN0)]
  have hfg : MO.FG := by
    have : IsNoetherian (v.adicCompletionIntegers F) MO := isNoetherian_of_le hle
    rw [← Module.Finite.iff_fg]
    infer_instance
  have htop : Submodule.span (Fv F v) (MO : Set (Matrix (Fin b) (Fin a) (Fv F v))) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨n, hn, hnw⟩ := hsp w
    have h1 : w = (n : Fv F v)⁻¹ • (n • w) := by
      rw [← Nat.cast_smul_eq_nsmul (Fv F v), inv_smul_smul₀ (hq n hn)]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hnw)
  have hlat : Submodule.IsLattice (Fv F v) MO := ⟨hfg, htop⟩

  obtain ⟨B, hBw, hBdet⟩ := exists_mul_map H G
  have hdetB : LinearMap.det B ≠ 0 := by
    rw [hBdet, hG, hH]
    exact mul_ne_zero (pow_ne_zero _ x.ne_zero) (pow_ne_zero _ y.ne_zero)
  have hBbij : Function.Bijective B := by
    obtain ⟨U, hU⟩ := (LinearMap.isUnit_iff_isUnit_det B).2 (Ne.isUnit hdetB)
    have h1 : ∀ w, U.inv (B w) = w := fun w => by
      rw [← hU]; exact LinearMap.congr_fun U.inv_val w
    have h2 : ∀ w, B (U.inv w) = w := fun w => by
      rw [← hU]; exact LinearMap.congr_fun U.val_inv w
    exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

  obtain ⟨π0, hπ0⟩ := v.valuation_exists_uniformizer' F
  set pK : Fv F v := algebraMap F (Fv F v) (π0 : F) with hpK
  have hpv : Valued.v pK = WithZero.exp (-1) := by
    have h1 : Valued.v pK = v.valuation F (π0 : F) := v.valuedAdicCompletion_eq_valuation' (π0 : F)
    rw [h1]
    exact hπ0
  have hpmem : pK ∈ v.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hpv]
    exact le_of_lt (by decide)
  set p : v.adicCompletionIntegers F := ⟨pK, hpmem⟩ with hp_def
  have hirr : Irreducible p := GlobalTheory.SplitUnif.irreducible_of_valued v p hpv
  have hpK0 : pK ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpv
    exact WithZero.zero_ne_coe hpv

  have hP : ∀ z : 𝓞 F, z ∈ v.asIdeal ↔ Valued.v (algebraMap F (Fv F v) (z : F)) < 1 := by
    intro z
    have h1 : Valued.v (algebraMap F (Fv F v) (z : F)) = v.valuation F (z : F) :=
      v.valuedAdicCompletion_eq_valuation' (z : F)
    rw [h1]
    exact (v.valuation_lt_one_iff_mem (K := F) z).symm
  have hcard : Nat.card (v.adicCompletionIntegers F ⧸ Ideal.span {p}) = Ideal.absNorm v.asIdeal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer p).1 hirr]
    exact GlobalTheory.SplitUnif.card_residueField v (algebraMap F (Fv F v)) v (fun _ => rfl) hP
  obtain ⟨m, u, hdu, hidx⟩ := relIndex_comap_lattice MO B hBbij
    (fun w hw => by rw [hBw]; exact hst w hw) hirr
  have e2 : MO.toAddSubgroup.comap B.toAddMonoidHom = M' := AddSubgroup.ext fun w => by
    rw [AddSubgroup.mem_comap, hM']
    change B w ∈ M ↔ _
    rw [hBw]
  have e1 : MO.toAddSubgroup = M := AddSubgroup.ext fun _ => Iff.rfl
  rw [e2, e1, hcard] at hidx

  have hu0 : algebraMap (v.adicCompletionIntegers F) (Fv F v) (u : v.adicCompletionIntegers F) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
  set U : (Fv F v)ˣ := Units.mk0 _ hu0 with hU
  set Pu : (Fv F v)ˣ := Units.mk0 pK hpK0 with hPu
  have hunits : x ^ b * y ^ a * U = Pu ^ m := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, U, Pu, Units.val_mk0]
    rw [← hG, ← hH, ← hBdet]
    exact hdu
  have hU1 : absV F v U = 1 := by
    have hle1 : Valued.v ((U : Fv F v)) ≤ 1 := (u : v.adicCompletionIntegers F).2
    have hnot : ¬ Valued.v ((U : Fv F v)) < 1 := fun hlt =>
      (IsLocalRing.notMem_maximalIdeal.2 u.isUnit) ((GlobalTheory.SplitUnif.mem_max v _).2 hlt)
    have hv1 : Valued.v ((U : Fv F v)) = 1 := le_antisymm hle1 (not_lt.1 hnot)
    rw [absV, hv1, WithZero.log_one, zpow_zero]
  have hP1 : absV F v Pu = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹ := by
    rw [absV, hPu, Units.val_mk0, hpv, WithZero.log_exp, _root_.zpow_neg_one]
  have hkey : absV F v x ^ b * absV F v y ^ a = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹ ^ m := by
    have h1 := congrArg (absV F v) hunits
    rw [absV_mul, absV_mul, absV_pow, absV_pow, absV_pow, hU1, mul_one, hP1] at h1
    exact h1
  rw [hidx, hkey, inv_pow, inv_inv, Nat.cast_pow]
end GlobalTheory.SplitLinear
