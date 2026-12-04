-- Prove2me | solution 1 for Formalism.L2.SG.Pf.pserRph_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:33:23.692989+00:00
-- url     : https://prove2.me/submissions/4b3fbbf0-6bb1-4bec-96c8-30bb7c217a36

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Theorems.hex_d2.hex_59.Thm_Formalism_L2_SG_Pf_muf_right
import Theorems.hex_e2.hex_e3.Thm_Formalism_L2_SG_Pf_InHHLeaf_poincE_left_inv
import Theorems.hex_c1.hex_d9.Thm_Formalism_L2_SG_Pf_InHHLeaf_img_mul
import Theorems.hex_79.hex_d1.Thm_Formalism_L2_SG_Pf_InHHLeaf_unfold_lint
import Theorems.hex_c2.hex_a5.Thm_Formalism_L2_SG_Pf_one_le_mult
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_32.hex_f9.Thm_Formalism_L2_SG_Pf_gf_secondCountable
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_ea.hex_e2.Thm_Formalism_MainNotions_LeviCoordinates_rr_exists_meas_rep
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_7b.hex_a2.Thm_Formalism_MainNotions_LeviCoordinates_rrkb_lint
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_05.hex_e0.Thm_PI_FoldMult_UnitaryGroupMassFormula_one_le_mult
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
open MeasureTheory Formalism.MainNotions.LeviCoordinates
open scoped ENNReal
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) : PserRph X u hK := by
  intro hOK hPI hPP T Dt hD
  have := X.B.sf
  have := X.B.haar
  have := gf_secondCountable X.B.I
  have := muf_right X
  have := rr_muA_sigmaFinite X.B.I X.B.μf
  have := rr_muA_left X.B.I X.B.μf
  have := rr_muA_right X.B.I X.B.μf
  obtain ⟨⟨Fs, hFs⟩, Ω₀, a, hc, h1, hT⟩ := hOK
  have hFD := rr_FD_of X.B.I X.B.μf X.B.fund X.B.fund_spec
  have hS : Srat X u ≤ rr_GF X.B.I := inf_le_left
  obtain ⟨r, hrm, hr⟩ := rr_exists_meas_rep hFD
  set f : X.B.I.GA → ℝ≥0∞ := fun w => ‖Ph X u hK T w‖ₑ with hfdef
  have hfm : Measurable f := (hPP T).1.enorm
  have hfinv : ∀ s ∈ Srat X u, ∀ y, f (s * y) = f y := fun s hs y => by
    simp only [hfdef, (hPP T).2.1 s hs y]
  set F : X.B.I.GA → ℝ≥0∞ := fun w => ∑' δ : Dt, f ((δ : X.B.I.GA) * w) with hFdef
  have hDc : Dt.Countable :=
    (Set.countable_coe_iff.1 (inferInstance : Countable (rr_GF X.B.I))).mono hD.1
  have := hDc.to_subtype
  have hFm : Measurable F := Measurable.ennreal_tsum fun δ => hfm.comp (measurable_const_mul _)
  have hFinv : ∀ γ ∈ rr_GF X.B.I, ∀ w, F (γ * w) = F w := fun γ hγ w =>
    InHHLeaf.poincE_left_inv (Srat X u) Dt hD f hfinv γ hγ w

  have hC : ∫⁻ y in X.B.fund, F y ∂(X.B.I.muA X.B.μf) < ⊤ := by
    rw [InHHLeaf.unfold_lint hFD (Srat X u) hS Dt hD Fs hFs f hfm hfinv]
    refine lt_of_le_of_lt ?_ ((hT T).2 Ω₀ hc Fs hFs)
    unfold Formalism.L2.SG.PoincareSeriesSquareIntegrable.multiplicityLIntegral
    refine lintegral_mono fun y => ?_
    calc f y = 1 * ‖Ph X u hK T y‖ₑ := by rw [one_mul]
      _ ≤ _ := mul_le_mul' (one_le_mult _ _ h1 y) le_rfl

  set φ' := hPI.1.aemeasurable.mk X.ph with hφ'
  have hφ'm : Measurable φ' := hPI.1.aemeasurable.measurable_mk
  have hφφ' : X.ph =ᵐ[Formalism.L2.SG.ProjRows.muInf X.B.I] φ' := hPI.1.aemeasurable.ae_eq_mk
  set ι : X.B.I.Ginf → X.B.I.GA := fun z => (z, (1 : X.B.I.Gf)) with hι
  have hιm : Measurable ι := measurable_id.prodMk measurable_const
  set K : X.B.I.GA × X.B.I.Ginf → ℝ≥0∞ := fun p => ‖φ' p.2‖ₑ * F (p.1 * ι p.2) with hKdef
  have hKm : Measurable K := (hφ'm.comp measurable_snd).enorm.mul (hFm.comp (measurable_fst.mul (hιm.comp measurable_snd)))
  set J : X.B.I.GA → ℝ≥0∞ := fun y => ∫⁻ z, K (y, z) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) with hJdef
  have hJm : Measurable J := hKm.lintegral_prod_right'
  have hJint : ∫⁻ y in X.B.fund, J y ∂(X.B.I.muA X.B.μf) < ⊤ := by
    rw [hJdef, lintegral_lintegral_swap (f := fun y z => K (y, z)) hKm.aemeasurable]
    have e1 : ∀ z, ∫⁻ y in X.B.fund, K (y, z) ∂(X.B.I.muA X.B.μf) =
        ‖φ' z‖ₑ * ∫⁻ y in X.B.fund, F y ∂(X.B.I.muA X.B.μf) := by
      intro z
      simp only [hKdef]
      rw [lintegral_const_mul (f := fun y => F (y * ι z)) _ (hFm.comp (measurable_mul_const _))]
      congr 1
      rw [← rrkb_lint hFD hr (ι z) hFm]
      refine lintegral_congr fun x => ?_
      obtain ⟨γ, hγ, e, -⟩ := hr (x * ι z)
      rw [e, hFinv γ hγ]
    simp only [e1]
    rw [lintegral_mul_const _ hφ'm.enorm]
    refine ENNReal.mul_lt_top ?_ hC
    exact (hPI.congr hφφ').2
  have hJae : ∀ᵐ y ∂((X.B.I.muA X.B.μf).restrict X.B.fund), J y < ⊤ :=
    ae_lt_top hJm hJint.ne
  have hJinv : ∀ γ ∈ rr_GF X.B.I, ∀ y, J (γ * y) = J y := by
    intro γ hγ y
    simp only [hJdef, hKdef, mul_assoc, hFinv γ hγ]
  have hJall : ∀ᵐ y ∂(X.B.I.muA X.B.μf), J y < ⊤ := by
    set B := {y | ¬ J y < ⊤} with hB
    have hBD : X.B.I.muA X.B.μf (B ∩ X.B.fund) = 0 := by
      rw [← Measure.restrict_apply' hFD.meas]
      exact hJae
    have hsub : B ⊆ ⋃ γ : rr_GF X.B.I, (fun y => (γ : X.B.I.GA)⁻¹ * y) '' (B ∩ X.B.fund) := by
      intro y hy
      obtain ⟨γ, hγ, hyD⟩ := hFD.cov y
      refine Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, γ * y, ⟨?_, hyD⟩, by simp⟩
      show ¬ J (γ * y) < ⊤
      rw [hJinv γ hγ]; exact hy
    refine measure_mono_null hsub (measure_iUnion_null fun γ => ?_)
    rw [InHHLeaf.img_mul, measure_preimage_mul]
    exact hBD
  filter_upwards [hJall] with y hy
  unfold Pser Formalism.L2.SG.PoincareSeriesSquareIntegrable.poinc
  have hmeas : ∀ δ : Dt, AEStronglyMeasurable
      (fun z => X.ph z * Ph X u hK T ((δ : X.B.I.GA) * (y * (z, 1)))) (Formalism.L2.SG.ProjRows.muInf X.B.I) := by
    intro δ
    have := ((hPP T).2.2.2 ((δ : X.B.I.GA) * y)).1
    simpa [mul_assoc] using this.1
  have hsum : ∑' δ : Dt, ∫⁻ z, ‖X.ph z * Ph X u hK T ((δ : X.B.I.GA) * (y * (z, 1)))‖ₑ
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) ≠ ⊤ := by
    rw [← lintegral_tsum fun δ => (hmeas δ).enorm]
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hy)
    simp only [hJdef, hKdef, hFdef, hfdef]
    refine lintegral_congr_ae (hφφ'.mono fun z hz => ?_)
    beta_reduce
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun δ => ?_
    rw [enorm_mul, hz]
  simp only [← tsum_mul_left]
  rw [integral_tsum hmeas hsum]
  refine tsum_congr fun δ => ?_
  have := ((hPP T).2.2.2 ((δ : X.B.I.GA) * y)).2
  simpa [mul_assoc] using this
end Formalism.L2.SG.Pf
