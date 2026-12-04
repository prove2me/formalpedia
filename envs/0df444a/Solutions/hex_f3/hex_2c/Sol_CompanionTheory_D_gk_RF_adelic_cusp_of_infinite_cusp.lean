-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.adelic_cusp_of_infinite_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:52.811431+00:00
-- url     : https://prove2.me/submissions/c807d93c-c3f9-4a80-b49f-83ecb7f04aa8

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_cc.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdelClassFin
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_08.hex_c1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_PBAdel
import Theorems.hex_7a.hex_0f.Thm_CompanionTheory_D_gk_RF_exists_GF
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
import Theorems.hex_14.hex_5a.Thm_Formalism_L2_SG_Pf_finite_adeles_group_t2
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
import Theorems.hex_b4.hex_44.Thm_PIW_AdelClassFin_FinCl_mono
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
import Theorems.hex_53.hex_6b.Thm_adelic_class_set_finite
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
open MeasureTheory Topology Filter Set Matrix NumberField
open scoped ENNReal Pointwise InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.MainNotions.LeviCoordinates
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : CuspInf → CongK → CuspAdel := by
  intro hCI hCK I μf _ _ Γ hΓ Kp hKo hKc ph hph hconv U hU
  have : SecondCountableTopology I.Gf := rr_secondCountable I μf
  have : (I.muA μf).IsMulLeftInvariant := rr_muA_left I μf
  have : T2Space I.Gf := Formalism.L2.SG.Pf.finite_adeles_group_t2 I
  have hmem : ∀ {g : I.GA}, g ∈ I.GFset → g ∈ Γ := fun h => by rw [← SetLike.mem_coe, hΓ]; exact h
  obtain ⟨S, hS⟩ := _root_.adelic_class_set_finite I Kp hKo
  have hU' : (fun g : I.Ginf => ((g, 1) : I.GA)) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hU
  have hs : ∀ s : I.Gf, ∃ M : ℕ, 1 ≤ M ∧ ∀ g ∈ GamSet I M, ∃ x, s⁻¹ * x * s ∈ Kp ∧ (g, x) ∈ I.GFset := fun s =>
    hCK I ((fun x => s⁻¹ * x * s) ⁻¹' Kp) ((hKo.preimage (by fun_prop)).mem_nhds (by simp))
  choose M hM hMK using hs
  choose C hC hCy using fun s => hCI I (M s) (hM s) ph hph hconv _ hU'
  refine ⟨⋃ s ∈ S, C s ×ˢ ((fun k => s * k) '' Kp), S.isCompact_biUnion fun s _ =>
    (hC s).prod (hKc.image (continuous_const.mul continuous_id)), fun x => ?_⟩
  obtain ⟨γf, hγf, s, hsS, k, hk, hx⟩ := hS x.2
  obtain ⟨g₀, hg₀⟩ := exists_GF I γf hγf
  obtain ⟨y, hxe⟩ : ∃ y : I.Ginf, x = (g₀, γf) * (y, s * k) :=
    ⟨g₀⁻¹ * x.1, Prod.ext (by simp) (by simp [hx, mul_assoc])⟩
  generalize ((g₀, γf) : I.GA) = γ₀ at hxe hg₀
  rcases hCy s y with ⟨γ, hγ, hγy⟩ | ⟨ν, hν, hνU, hv⟩
  · obtain ⟨xf, hxf, hGF⟩ := hMK s γ hγ
    refine Or.inl ⟨(γ, xf) * γ₀⁻¹, Γ.mul_mem (hmem hGF) (Γ.inv_mem (hmem hg₀)), mem_iUnion₂.2 ⟨s, hsS, ?_⟩⟩
    rw [hxe, mul_assoc, inv_mul_cancel_left]
    exact ⟨hγy, s⁻¹ * xf * s * k, Kp.mul_mem hxf hk, by simp [mul_assoc]⟩
  right
  let j : I.Ginf → I.GA := fun m => γ₀ * (m, 1) * γ₀⁻¹
  have hjE : MeasurableEmbedding j :=
    (measurableEmbedding_mulRight γ₀⁻¹).comp ((measurableEmbedding_mulLeft γ₀).comp
      (measurableEmbedding_prod_mk_right 1))
  refine ⟨ν.map j, Measure.isProbabilityMeasure_map hjE.measurable.aemeasurable, hjE.ae_map_iff.2 (hνU.mono fun m hm => ?_),
    fun h hh z hz => ?_⟩
  · have : x⁻¹ * j m * x = (y⁻¹ * m * y, 1) := by
      rw [hxe]
      refine Prod.ext ?_ ?_ <;> simp [j, mul_assoc]
    rw [this]
    exact hm
  have hK0 : μf Kp ≠ 0 := (hKo.measure_pos μf ⟨1, Kp.one_mem⟩).ne'
  have hK1 : μf Kp ≠ ∞ := hKc.measure_lt_top.ne
  obtain ⟨hhc, B, hB⟩ := hh.1
  have hright : ∀ k ∈ Kp, ∀ g f, h (g, f * k) = h (g, f) := fun k hk g f => by
    rw [hh.2.2 (g, f * k), hh.2.2 (g, f),
      ← integral_mul_left_eq_self (fun w => phK I μf ph Kp w * h ((g, f) * w)) ((1, k) : I.GA)]
    congr 1
    funext w
    have e1 : phK I μf ph Kp ((1, k) * w) = phK I μf ph Kp w := by
      simp only [phK, Prod.fst_mul, Prod.snd_mul, one_mul]
      congr 1
      by_cases hw : w.2 ∈ Kp
      · rw [indicator_of_mem (show w.2 ∈ (Kp : Set I.Gf) from hw),
          indicator_of_mem (show k * w.2 ∈ (Kp : Set I.Gf) from Kp.mul_mem hk hw)]
      · rw [indicator_of_notMem (show w.2 ∉ (Kp : Set I.Gf) from hw), indicator_of_notMem
          (show k * w.2 ∉ (Kp : Set I.Gf) from fun h => hw ((Kp.mul_mem_cancel_left hk).1 h))]
    rw [e1, ← mul_assoc ((g, f) : I.GA), show ((g, f) : I.GA) * (1, k) = (g, f * k) by simp]
  have hind : Integrable ((Kp : Set I.Gf).indicator fun _ => (((μf Kp).toReal⁻¹ : ℝ) : ℂ)) μf :=
    (integrable_indicator_iff hKo.measurableSet).2 (integrableOn_const hK1)
  have h0 := hv (fun g => h (g, s)) ⟨hhc.comp (by fun_prop), B, fun _ => hB _⟩
    (fun γ hγ g => by
      obtain ⟨xf, hxf, hGF⟩ := hMK s γ hγ
      have := hh.2.1 _ (hmem hGF) (g, s)
      rw [Prod.mk_mul_mk, show xf * s = s * (s⁻¹ * xf * s) by group, hright _ hxf] at this
      exact this)
    (fun g => by
      have e1 : (fun w : I.GA => phK I μf ph Kp w * h ((g, s) * w)) = fun w => (ph w.1 * h (g * w.1, s)) *
          (Kp : Set I.Gf).indicator (fun _ => (((μf Kp).toReal⁻¹ : ℝ) : ℂ)) w.2 := by
        funext w
        by_cases hw : w.2 ∈ Kp
        · have : h ((g, s) * w) = h (g * w.1, s) := hright _ hw _ _
          rw [this, phK]; ring
        · simp only [phK, indicator_of_notMem (show w.2 ∉ (Kp : Set I.Gf) from hw), mul_zero, zero_mul]
      rw [hh.2.2 (g, s), e1]
      refine (integral_prod_mul (μ := muInf I) (ν := μf) (fun z => ph z * h (g * z, s)) _).trans ?_
      rw [integral_indicator_const _ hKo.measurableSet, Measure.real, Complex.real_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ENNReal.toReal_pos hK0 hK1).ne', Complex.ofReal_one, mul_one]) (y * z.1)
  rw [hjE.integral_map, ← h0]
  congr 1
  funext m
  have : j m * x * z = γ₀ * (m * (y * z.1), s * (k * z.2)) := by
    rw [hxe]
    refine Prod.ext ?_ ?_ <;> simp [j, mul_assoc]
  rw [this, hh.2.1 _ (hmem hg₀), hright _ (Kp.mul_mem hk hz)]
end CompanionTheory.D.gk.RF
