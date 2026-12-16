-- Prove2me | solution 1 for GlobalTheory.InvertIdeal.exists_model_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:26:46.089612+00:00
-- url     : https://prove2.me/submissions/09483495-034d-419c-8ea0-4348b991bb30

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_2f.hex_f3.Thm_GlobalTheory_Cartier_Presents_generatesAt_rat_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_59.hex_84.Thm_GlobalTheory_IntModel_exists_flat_model_two
import Theorems.hex_44.hex_94.Thm_GlobalTheory_IntModel_topologicalKrullDim_eq_succ
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_e3.Thm_GlobalTheory_WeightGen_exists_mem_chart
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CechPic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.InvertIdeal
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.InvertIdeal
theorem _root_.solution {Y : Var F} (M : TrueGeo.Model Y) (E : Y.Dv) {n : ℕ} (w : Fin (n + 1) → Y.H0 E)
    (hw : ∀ x, ∃ a, E.GeneratesAt x (w a : Y.Fn)) :
    ∃ (N : TrueGeo.Model Y) (π : N.X ⟶ M.X), N.j ≫ π = M.j ∧ π ≫ M.p = N.p ∧ haveI := N.ar.isIntegral
      ∀ x : N.X, ∃ a, (w a : Y.Fn) ≠ 0 ∧ ∀ b, ∃ g, RegAt x g ∧ fnMap N.j (j_gen_specializes N) g * w a = w b := by
  have P := presents_toLB E
  let t : Fin (n + 1) → (Y.lb E).Sec := fun a => Var.sec (w a)
  have hgen (a) (x : Y.X) : E.GeneratesAt x (w a : Y.Fn) ↔ x ∈ nonzeroLocus (t a) := by
    rw [← P.generatesAt_rat_iff, Var.rat_sec]
  have ht : ⨆ a, nonzeroLocus (t a) = ⊤ := top_le_iff.1 fun x _ =>
    have ⟨a, ha⟩ := hw x
    Opens.mem_iSup.2 ⟨a, (hgen a x).1 ha⟩
  let c := Y.str ≫ spMap (algebraMap (𝓞 F) F)
  obtain ⟨X, q, j, hX, hq, hfl, H, ⟨π, hπ₁, hπ₂⟩, g, hg₁, hg₂⟩ := IntModel.exists_flat_model_two (O := 𝓞 F) Y.str
    Y.isProjOver M.ar.isProjOver ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩ M.pb.w (ProjSpace.toProj_str c t ht)
  have := CommonModel.isProper_of_isProjOver hq
  have hZ : Flat (spMap (Int.castRingHom (𝓞 F))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := 𝓞 F)).2 inferInstance
  have har : IsArithVar q Y.dim := ⟨inferInstance, inferInstance, hX, hq, inferInstance,
    IntModel.topologicalKrullDim_eq_succ (RingOfIntegers.not_isField F) H Y.topologicalKrullDim_eq⟩
  let N : TrueGeo.Model Y := ⟨X, q, har, j, H⟩
  refine ⟨N, π, hπ₁, hπ₂, fun x => ?_⟩
  obtain ⟨a, ha⟩ := ProjSpace.exists_mem_chart (𝓞 F) n (g x)
  let W : X.Opens := g ⁻¹ᵁ ProjSpace.chart (𝓞 F) n a
  have hx : x ∈ W := ha
  have hη : j (genericPoint Y.X) ⤳ genericPoint X := j_gen_specializes N
  have h : genericPoint Y.X ∈ j ⁻¹ᵁ W := hη.mem_open W.isOpen (gen_mem hx)
  have hU₀ : j ⁻¹ᵁ W ≤ (j ≫ g) ⁻¹ᵁ ProjSpace.chart (𝓞 F) n a := le_rfl
  have hU : j ⁻¹ᵁ W ≤ ProjSpace.toProj c t ht ⁻¹ᵁ ProjSpace.chart (𝓞 F) n a := hg₁ ▸ hU₀
  refine ⟨a, ((hgen _ _).2 ((ProjSpace.toProj_preimage_chart c t ht _).le (hU h))).ne_zero, fun b =>
    ⟨_, regAt_fnOf hx (gen_mem hx) (ProjSpace.pullRatio g W a le_rfl b), ?_⟩⟩
  have hf : j.app W (ProjSpace.pullRatio g W a le_rfl b) = ProjSpace.pullRatio (ProjSpace.toProj c t ht) _ a hU b := by
    refine Eq.trans ?_ (ProjSpace.pullRatio_of_eq hg₁ hU₀ _)
    rw [Scheme.Hom.app_eq_appLE]
    exact congrArg (fun ψ => ψ.hom (ProjSpace.ratio (𝓞 F) n a b)) (Scheme.Hom.appLE_comp_appLE j g _ _ _ le_rfl le_rfl)
  obtain ⟨m, hm⟩ := exists_chart P.isLB (genericPoint Y.X)
  have e := congrArg (fnOf _ (memInf h hm)) (ProjSpace.sec_eq_pullRatio_toProj_mul c t ht a b m
    (W := j ⁻¹ᵁ W ⊓ (Y.lb E).U m) (inf_le_left.trans hU) inf_le_right)
  rw [map_mul, fnOf_resG, fnOf_resG, ← P.rat_mul, ← P.rat_mul, Var.rat_sec, Var.rat_sec,
    ← ProjSpace.resG_pullRatio (hi := hU) inf_le_left, fnOf_resG, ← mul_assoc] at e
  rw [mul_right_cancel₀ (Units.ne_zero _) e, ← hf]
  exact congrArg (· * _) (fnMap_fnOf j hη _ h _)
end GlobalTheory.InvertIdeal
