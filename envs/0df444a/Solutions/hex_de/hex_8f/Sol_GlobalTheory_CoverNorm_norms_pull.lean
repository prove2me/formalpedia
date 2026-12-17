-- Prove2me | solution 1 for GlobalTheory.CoverNorm.norms_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:36.627149+00:00
-- url     : https://prove2.me/submissions/4e3e8a2e-5fdf-443d-b12c-02dfccdff7a6

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalCoordinatesExtendProjectiveSpace
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Theorems.hex_c1.hex_2a.Thm_GlobalTheory_CoverNorm_appLE_apply_congr
import Theorems.hex_66.hex_1a.Thm_GlobalTheory_CoverNorm_unitAt_fnMap_of
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_16.hex_37.Thm_GlobalTheory_AnalyticHom_chart_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CubBox_chart_le
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_84.hex_43.Thm_GlobalTheory_Frames_Glue_chart_le
import Theorems.hex_c0.hex_25.Thm_GlobalTheory_Frames_Model_chart_le
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_ProjSpace_comp_genericPoint_specializes
import Theorems.hex_3d.hex_d4.Thm_GlobalTheory_ProjSpace_fnMap_comp
import Theorems.hex_75.hex_b4.Thm_GlobalTheory_ProjSpace_fnMap_congr
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_ProjSpace_fnOf_appLE
import Theorems.hex_02.hex_d9.Thm_GlobalTheory_ProjSpace_regAt_fnMap_of
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_85.hex_00.Thm_GlobalTheory_PullIso_val_pull_g
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_4f.hex_0d.Thm_GlobalTheory_TrueGeo_InducedPull_chart_le
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_TrueGeo_InducedPull_inf_le
import Theorems.hex_35.hex_65.Thm_GlobalTheory_TrueGeo_InducedPull_val_pull_g
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_TrueGeo_ProjTest_ratVal_eq_valAt
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_TrueGeo_Res_ratVal_eq_valAt
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_TrueGeo_SmallSec_ratVal_eq_valAt
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_bc.Thm_P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.CoverNorm
namespace GlobalTheory.CoverNorm
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (V' : Cover Y) (b : V'.X ⟶ V.X)
    (hb : b ≫ V.p = V'.p) (g : V'.G ⟶ V.G), V'.j ≫ b = g ≫ V.j → g ≫ V.π = V'.π →
    g (genericPoint V'.G) = genericPoint V.G → ∀ (L : HermLB V.p) (f : Y.X → Y.Fn) (a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ)
    (l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ), Norms V L f a l → Norms V' (L.pull b hb) f a l := by
  intro F _ _ Y V V' b hb g hj hπ hg L f a l h
  obtain ⟨r, hr, hu, hc, hfin⟩ := h
  have hgη : g (genericPoint V'.G) ⤳ genericPoint V.G := specializes_of_eq hg
  set ψ := SmallSec.fnMap g hgη with hψ
  obtain ⟨hη, e⟩ := V.φ_eq_fnMap
  obtain ⟨hη', e'⟩ := V'.φ_eq_fnMap
  have hφ : ∀ t, V'.φ t = ψ (V.φ t) := by
    intro t
    rw [e', e, ← ProjSpace.fnMap_comp g V.π hgη hη (ProjSpace.comp_genericPoint_specializes _ _ hgη hη) t]
    exact ProjSpace.fnMap_congr hπ.symm _ _ _
  have hπx : ∀ x, V.π (g x) = V'.π x := fun x => by rw [← hπ]; rfl
  have hch : ∀ (i : ((L.pull b hb).B.pull V'.j).ι), ∀ x ∈ ((L.pull b hb).B.pull V'.j).U i,
      g x ∈ (L.B.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) := by
    intro i x hx
    have h1 := Set.mem_iInter.1 (InducedPull.chart_le L.B b V'.j i hx) PUnit.unit
    have h2 : (V'.j ≫ b) x = V.j (g x) := by rw [hj]; rfl
    refine Set.mem_iInter.2 fun _ => ?_
    show V.j (g x) ∈ L.B.U _
    rw [← h2]
    exact h1
  let r' : ((L.pull b hb).B.pull V'.j).ι → V'.G.functionFieldˣ :=
    fun i => Units.map ψ.toMonoidHom (r fun _ => i PUnit.unit PUnit.unit)
  have hr' : ∀ i, (r' i : V'.G.functionField) = ψ (r fun _ => i PUnit.unit PUnit.unit) := fun _ => rfl
  refine ⟨r', ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 : genericPoint V.G ∈ (L.B.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) ⊓
        (L.B.pull V.j).U (fun _ => j PUnit.unit PUnit.unit) := by
      rw [← hg]
      exact ⟨hch i _ hij.1, hch j _ hij.2⟩
    have le : ((L.pull b hb).B.pull V'.j).U i ⊓ ((L.pull b hb).B.pull V'.j).U j ≤
        g ⁻¹ᵁ ((L.B.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) ⊓ (L.B.pull V.j).U (fun _ => j PUnit.unit PUnit.unit)) :=
      fun x hx => ⟨hch i x hx.1, hch j x hx.2⟩
    rw [hr', hr', hr _ _ h0, map_mul, ← ProjSpace.fnOf_appLE g hgη le h0 hij]
    congr 2
    have k1 := InducedPull.val_pull_g L.B V.j (fun _ => i PUnit.unit PUnit.unit) (fun _ => j PUnit.unit PUnit.unit)
      (InducedPull.inf_le _ _ _ _)
    have k2 := InducedPull.val_pull_g (L.B.pull b) V'.j i j (InducedPull.inf_le _ _ _ _)
    have k3 := InducedPull.val_pull_g L.B b (i PUnit.unit) (j PUnit.unit) (InducedPull.inf_le _ _ _ _)
    refine (congrArg _ k1).trans (k2.trans ?_).symm
    refine (congrArg _ k3).trans ?_
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_apply_congr hj _ _ _ _ _
  · intro i x hx
    rw [hr', hφ, ← map_mul, ← hπx]
    exact unitAt_fnMap_of g hgη (hu _ _ (hch i x hx))
  · intro σ z y y' i e1 e2 hi
    let z0 : CxPts (V.π ≫ Y.str) σ := ⟨z.1 ≫ g, by rw [Category.assoc, ← Category.assoc g, hπ]; exact z.2⟩
    let y0 := Points.PtsOver.map b hb _ y'
    have e1' : y.1 = z0.1 ≫ V.π := by
      rw [e1]
      show z.1 ≫ V'.π = (z.1 ≫ g) ≫ V.π
      rw [Category.assoc, hπ]
    have e2' : y0.1 = z0.1 ≫ V.j := by
      show y'.1 ≫ b = (z.1 ≫ g) ≫ V.j
      rw [e2, Category.assoc, hj, Category.assoc]
    have hi0 : under z0 ∈ (L.B.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) := hch i _ hi
    have H := hc σ z0 y y0 (fun _ => i PUnit.unit PUnit.unit) e1' e2' hi0
    have hπ0 : V.π (under z0) = under y := by
      show _ = y.1 _
      rw [e1']
      rfl
    have hU := hu _ _ hi0
    rw [hπ0] at hU
    have hw : ((L.pull b hb).φ _).φ (i PUnit.unit) y' = (L.φ _).φ (i PUnit.unit PUnit.unit) y0 :=
      (L.φ _).pull_φ b hb (i PUnit.unit) y'
    rw [H, hr', hφ, ← map_mul, hw, SmallSec.ratVal_eq_valAt z (ProjSpace.regAt_fnMap_of g hgη hU.regAt),
      SmallSec.ratVal_eq_valAt z0 hU.regAt, SmallSec.valAt_fnMap g hgη z.1 hU.regAt]
  · intro v e y z yt i e1 e2 hi
    have e1' : (z ≫ g) ≫ V.π = y.1 := by rw [Category.assoc, hπ, e1]
    have e2' : spMap e.O.subtype ≫ (yt ≫ b) = (z ≫ g) ≫ V.j := by
      rw [← Category.assoc, e2, Category.assoc, hj, Category.assoc]
    have hi' : ⊤ ≤ (yt ≫ b) ⁻¹ᵁ L.B.U (i PUnit.unit PUnit.unit) :=
      fun x hx => Set.mem_iInter.1 (hi hx) PUnit.unit
    have H := hfin v e y (z ≫ g) (yt ≫ b) (fun _ => i PUnit.unit PUnit.unit) e1' e2' hi'
    have hmem : below (z ≫ g) ∈ (L.B.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) := by
      have h1 : ((z ≫ g) ≫ V.j) (IsLocalRing.closedPoint _) ∈ L.B.U (i PUnit.unit PUnit.unit) := by
        rw [← e2']
        exact hi' (Set.mem_univ _)
      exact Set.mem_iInter.2 fun _ => h1
    have hπ0 : V.π (below (z ≫ g)) = below y.1 := by
      rw [← e1']
      rfl
    have hU := hu _ _ hmem
    rw [hπ0] at hU
    rw [H, hr', hφ, ← map_mul, SmallSec.valAt_fnMap g hgη z hU.regAt]
end GlobalTheory.CoverNorm
