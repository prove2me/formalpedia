-- Prove2me | solution 1 for GlobalTheory.ThetaFibMaxG.thetaSub_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:53.838468+00:00
-- url     : https://prove2.me/submissions/823b47af-e241-47fe-a9c3-395d64cceb54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
import Theorems.hex_45.hex_8b.Thm_GlobalTheory_ThetaFibMaxG_iotaG_apply
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_ThetaFibMaxG_iotaG_eq_zero
import Theorems.hex_2c.hex_1b.Thm_GlobalTheory_ThetaFibMaxG_smul_mk
import Theorems.hex_70.hex_ab.Thm_GlobalTheory_ThetaFibMaxG_mem_pre
import Theorems.hex_38.hex_84.Thm_GlobalTheory_ThetaFibMaxG_coinv_lie
import Theorems.hex_c7.hex_5b.Thm_GlobalTheory_ThetaFibMaxG_coinv_cpt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_Translate_mem_pre
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_92.hex_d9.Thm_GlobalTheory_ThetaFibMax_coinv_cpt
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_ThetaFibMax_coinv_lie
import Theorems.hex_6d.hex_3c.Thm_GlobalTheory_ThetaFibMax_derivOp_eq
import Theorems.hex_38.hex_b3.Thm_GlobalTheory_ThetaFibMax_good_std
import Theorems.hex_aa.hex_a5.Thm_GlobalTheory_ThetaFibMax_mem_pre
import Theorems.hex_c7.hex_bc.Thm_GlobalTheory_ThetaFibMax_smul_mk
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_b4.hex_01.Thm_P2M_GlobalTheory_ThetaFibMax_acts_pure__40b23ca4d105
import Theorems.hex_76.hex_da.Thm_P2M_GlobalTheory_ThetaFibMax_hasDerivAt_pure__9174ceaf451d
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N)
variable {B M om Gd N hN}
namespace GlobalTheory.ThetaFibMaxG
theorem _root_.solution
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hGd : ∀ φ, Gd φ → Good M φ)
    (hP1 : ∀ γ ∈ Lines σ Y, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hP2 : ∀ k ∈ KInf σ Y B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (k, 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hNc : GlobalTheory.ThetaFac.CoinvLe B om (DG B M Gd) N)
    (hexD : ∀ γ ∈ Lines σ W, ∀ Φ ∈ DG B M Gd, ∃ Φ₁ ∈ DG B M Gd,
      ∀ x, HasDerivAt (fun t => om (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0)
    (hkD : ∀ k ∈ KInf σ W B.emb, ∀ Φ ∈ DG B M Gd, om (1, k) Φ ∈ DG B M Gd)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Gd φ)
    (P₀ : Submodule ℂ (SInf F (Fin n × Fin d))) (hP₀ : GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P₀)
    (T : Submodule (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN)) :
    GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om
      (P₀ ⊓ ((T.restrictScalars ℂ).comap (iotaG B M om Gd N hN φ hφ)).map (M.Pol B.ψ B.emb).subtype) := by
  have hs := good_std hstd (hGd φ hφ)
  refine ⟨inf_le_left.trans hP₀.1, ?_, ?_, ?_, ?_⟩
  · intro γ hγ f hf f₁ h
    obtain ⟨h1, h2⟩ := coinv_lie hstd hGd hP1 hNc hφ γ hγ f hf f₁ h
    refine ⟨hP₀.2.1 γ hγ f hf f₁ h, (mem_pre B M om Gd N hN φ hφ T f₁).2 ⟨h1, ?_⟩⟩
    rw [(iotaG_eq_zero B M om Gd N hN φ hφ ⟨f₁, h1⟩).2 h2]
    exact zero_mem _
  · intro k hk f hf f₁ h
    obtain ⟨h1, h2⟩ := coinv_cpt hstd hGd hP2 hNc hφ k hk f hf f₁ h
    refine ⟨hP₀.2.2.1 k hk f hf f₁ h, (mem_pre B M om Gd N hN φ hφ T (f₁ - f)).2 ⟨sub_mem h1 hf, ?_⟩⟩
    rw [(iotaG_eq_zero B M om Gd N hN φ hφ ⟨f₁ - f, sub_mem h1 hf⟩).2 h2]
    exact zero_mem _
  · intro γ hγ f hf f₁ h
    obtain ⟨hfP₀, hfpre⟩ := hf
    obtain ⟨hfPol, hfT⟩ := (mem_pre B M om Gd N hN φ hφ T f).1 hfpre
    have hf₁P₀ := hP₀.2.2.2.1 γ hγ f hfP₀ f₁ h
    have hf₁Pol := hP₀.1 hf₁P₀
    refine ⟨hf₁P₀, (mem_pre B M om Gd N hN φ hφ T f₁).2 ⟨hf₁Pol, ?_⟩⟩
    have hA : derivOp (DG B M Gd) (fun t => om (1, γ (Multiplicative.ofAdd t))) (hexD γ hγ) ∈
        ops B om (DG B M Gd) := Or.inl ⟨γ, hγ, hexD γ hγ, rfl⟩
    have e : iotaG B M om Gd N hN φ hφ ⟨f₁, hf₁Pol⟩ =
        (⟨_, Algebra.subset_adjoin hA⟩ : AlgG B M om Gd) • iotaG B M om Gd N hN φ hφ ⟨f, hfPol⟩ := by
      rw [iotaG_apply, iotaG_apply, smul_mk B M om Gd N hN _ hA]
      congr 1
      exact Subtype.ext (derivOp_eq (hexD γ hγ) _ _ (hasDerivAt_pure' φ (hGd φ hφ).1 hs h)).symm
    rw [e]
    exact T.smul_mem _ hfT
  · intro k hk f hf f₁ h
    obtain ⟨hfP₀, hfpre⟩ := hf
    obtain ⟨hfPol, hfT⟩ := (mem_pre B M om Gd N hN φ hφ T f).1 hfpre
    have hf₁P₀ := hP₀.2.2.2.2 k hk f hfP₀ f₁ h
    have hf₁Pol := hP₀.1 hf₁P₀
    refine ⟨hf₁P₀, (mem_pre B M om Gd N hN φ hφ T f₁).2 ⟨hf₁Pol, ?_⟩⟩
    have hA : (om (1, k)).restrict (hkD k hk) ∈ ops B om (DG B M Gd) := Or.inr ⟨k, hk, hkD k hk, rfl⟩
    have e : iotaG B M om Gd N hN φ hφ ⟨f₁, hf₁Pol⟩ =
        (⟨_, Algebra.subset_adjoin hA⟩ : AlgG B M om Gd) • iotaG B M om Gd N hN φ hφ ⟨f, hfPol⟩ := by
      rw [iotaG_apply, iotaG_apply, smul_mk B M om Gd N hN _ hA]
      congr 1
      exact Subtype.ext (acts_pure' φ (hGd φ hφ).1 hs h).symm
    rw [e]
    exact T.smul_mem _ hfT
end GlobalTheory.ThetaFibMaxG
