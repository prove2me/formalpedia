-- Prove2me | solution 1 for PI.AprimeInfW.blockHaarV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:02.684317+00:00
-- url     : https://prove2.me/submissions/1ae535bc-e5b3-4ef0-9ce1-8be2ad517e49

import Mathlib
import Definitions.hex_57.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEmb
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_8d.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GaugeVolU
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Theorems.hex_ff.hex_aa.Thm_PI_AprimeInfW_embHom_val
import Theorems.hex_11.hex_5f.Thm_PI_AprimeInfW_embHom_injective
import Theorems.hex_8b.hex_50.Thm_PI_AprimeInfW_embHom_surjective
import Theorems.hex_1e.hex_20.Thm_PI_AprimeInfW_continuous_embHom
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_24.hex_d3.Thm_PI_AprimeInfG_embed_conjTranspose
import Theorems.hex_7f.hex_b2.Thm_PI_AprimeInfG_embed_restrict
import Theorems.hex_d7.hex_b5.Thm_PI_AprimeInfG_exp_embed
import Theorems.hex_7e.hex_b2.Thm_PI_AprimeInfG_restrict_embed
import Theorems.hex_5f.hex_43.Thm_PI_AprimeInfG_sum_norm_sq_embed
import Theorems.hex_a6.hex_d8.Thm_PI_AprimeInfW_continuous_expU
import Theorems.hex_40.hex_a9.Thm_PI_AprimeInfW_expU_val
import Theorems.hex_e5.hex_4e.Thm_PI_AprimeInfW_exp_block_col
import Theorems.hex_1c.hex_ad.Thm_PI_AprimeInfW_jm_true
import Theorems.hex_e5.hex_48.Thm_PI_AprimeInfW_lie_entry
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
namespace PI.AprimeInfW
theorem _root_.solution (hU : UkChart) (hG : GaugeVolUD) : BlockHaarV := by
  intro n ε S k hk hε _
  let e : Fin k ≃ S := (finCongr hk.symm).trans S.equivFin.symm
  obtain ⟨α, hα, L0, P0, r, D, f1, f2, f3, f4, hr, hDc, hD0, hDm, hDn, hinj, hdens⟩ := hU k (hG k).1
  have hJk := jm_true k

  let L₁ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := (blockEmbeddingLinearMap e).comp L0
  let P₁ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ α := P0.comp (resBLin e)
  have hL₁ : ∀ y, L₁ y = emb0 e (L0 y) := fun y => rfl
  have hblk : ∀ y, InBlock ε S (L₁ y) := by
    intro y
    refine ⟨?_, fun i j hij => ?_⟩
    · rw [hL₁, ← embed_conjTranspose, embed_mul_jm ε hε, jm_mul_embed ε hε]
      have h := f3 y
      rw [hJk, Matrix.mul_one, Matrix.one_mul] at h
      have := congrArg (emb0 e) h
      rw [show emb0 e (0 : Matrix (Fin k) (Fin k) ℂ) = 0 from (blockEmbeddingAddHom e).map_zero] at this
      rw [← this]
      exact ((blockEmbeddingAddHom e).map_add _ _).symm
    · rw [hL₁]
      rcases hij with hi | hj
      · simp [emb0, hi]
      · simp [emb0, hj]
  have hmem : ∀ y, expU ε (L₁ y) ∈ UstdSub ε S := by
    intro y i hi j
    show ((expU ε (L₁ y) : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) j i = _
    rw [expU_val _ _ (hblk y).1]
    exact exp_block_col S _ (hblk y).2 i hi j

  have hchart : ∀ y, embHom ε hε e (expU (fun _ : Fin k => true) (L0 y)) = ⟨expU ε (L₁ y), hmem y⟩ := by
    intro y
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    rw [embHom_val]
    show blkM e (((expU (fun _ : Fin k => true) (L0 y) : Formalism.REAL.UJ _) : (Matrix (Fin k) (Fin k) ℂ)ˣ) :
      Matrix (Fin k) (Fin k) ℂ) = ((expU ε (L₁ y) : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    rw [expU_val _ _ (f3 y), expU_val _ _ (hblk y).1, hL₁, exp_embed]
    rfl

  have hgpos : 0 < Formalism.MainNotions.S.Gauge.gaugeU (fun _ : Fin k => true) := (hG k).1.2
  have hvol := (hG k).2
  unfold Formalism.MainNotions.S.Gauge.muGauge at hvol
  rw [Measure.smul_apply, smul_eq_mul] at hvol
  have hfin : Formalism.REAL.muG (fun _ : Fin k => true) Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simp [hgpos])] at hvol
    exact ENNReal.ofReal_ne_top hvol.symm
  have hpos : Formalism.REAL.muG (fun _ : Fin k => true) Set.univ ≠ 0 :=
    (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  have : IsFiniteMeasure (Formalism.REAL.muG (fun _ : Fin k => true)) := ⟨lt_top_iff_ne_top.2 hfin⟩
  have hcE := continuous_embHom ε hε e
  let ν := (Formalism.REAL.muG (fun _ : Fin k => true)).map (embHom ε hε e)
  have hνu : ν Set.univ = Formalism.REAL.muG (fun _ : Fin k => true) Set.univ := by
    rw [Measure.map_apply hcE.measurable MeasurableSet.univ, Set.preimage_univ]
  refine ⟨α, hα, L₁, P₁, ν, r, D, hmem, fun z => ?_, fun M hM => ?_, hblk, fun z => ?_,
    isMulLeftInvariant_map (embHom ε hε e).toMulHom hcE.measurable (embHom_surjective ε hε e), inferInstance,
    ?_, hr, hDm, hDn, hDc, ?_, ?_, ?_, ?_, fun A hA hAm => ?_⟩
  · show P0 (resB e (emb0 e (L0 z))) = z
    rw [restrict_embed, f1]
  · show emb0 e (L0 (P0 (resB e M))) = M
    have hl : (resB e M)ᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) + Formalism.REAL.Jm (fun _ : Fin k => true) * resB e M = 0 := by
      rw [hJk, Matrix.mul_one, Matrix.one_mul]
      funext a b
      have h := congrFun (congrFun hM.1 (e a)) (e b)
      rw [PI.AprimeInfW.lie_entry] at h
      have ha : ((e a : S) : Fin n) ∈ S := (e a).2
      have hb : ((e b : S) : Fin n) ∈ S := (e b).2
      simp only [hε _ ha, hε _ hb, if_true, mul_one, one_mul] at h
      simpa [resB, Matrix.conjTranspose_apply] using h
    rw [f2 _ hl, embed_restrict e M hM.2]
  · rw [hL₁]
    unfold frob
    rw [sum_norm_sq_embed]
    exact f4 z
  · rw [hνu]; exact hpos
  · rw [hD0]; exact hgpos
  · rw [hνu, hD0]
    have := congrArg ENNReal.toReal hvol
    have hv0 : 0 ≤ Formalism.MainNotions.S.UnitaryVolumeMass.volU k := by
      unfold Formalism.MainNotions.S.UnitaryVolumeMass.volU; exact Finset.prod_nonneg fun i _ => by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hgpos.le), ENNReal.toReal_ofReal hv0] at this
    rw [← this]
    field_simp
  · exact (continuous_expU ε (fun y => L₁ y) L₁.continuous_of_finiteDimensional fun y => (hblk y).1).subtype_mk _
  · intro y hy y' hy' he'
    apply hinj hy hy'
    apply embHom_injective ε hε e
    rw [hchart, hchart]
    exact he'
  · have himg : (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) '' A =
        embHom ε hε e '' ((fun z => expU (fun _ : Fin k => true) (L0 z)) '' A) := by
      rw [Set.image_image]
      exact Set.image_congr fun y _ => (hchart y).symm
    have hcont : Continuous (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) :=
      (continuous_expU ε (fun y => L₁ y) L₁.continuous_of_finiteDimensional fun y => (hblk y).1).subtype_mk _
    have hinj' : Set.InjOn (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) A := by
      intro y hy y' hy' he'
      apply hinj (hA hy) (hA hy')
      apply embHom_injective ε hε e
      rw [hchart, hchart]
      exact he'
    have hmeas : MeasurableSet ((fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) '' A) :=
      hAm.image_of_continuousOn_injOn hcont.continuousOn hinj'
    rw [Measure.map_apply hcE.measurable hmeas, himg, (embHom_injective ε hε e).preimage_image]
    exact hdens A hA hAm
end PI.AprimeInfW
