-- Prove2me | solution 1 for GlobalTheory.VMetric.isIsometry_pull_orthSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:57.500817+00:00
-- url     : https://prove2.me/submissions/6ae07e91-cb96-41a2-871c-07d2e05d52ca

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_cd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometric
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_39.hex_14.Thm_GlobalTheory_Met_form_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_89.hex_73.Thm_GlobalTheory_PullPull_eq_map_of_frames
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_06.hex_d2.Thm_GlobalTheory_SiegelNormalForm_form_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_61.hex_80.Thm_GlobalTheory_VMetric_isOrthSum_orthSum
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open GlobalTheory.Points
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.VMetric
namespace GlobalTheory.VMetric
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X Y : Scheme.{0}) (p : X ⟶ Sp k) (q : Y ⟶ Sp k) (E₁ E₂ : X.Modules) (r s : ℕ) (h₁ : VMetric p E₁ r) (h₂ : VMetric p E₂ s) (π : Y ⟶ X) (hπ : π ≫ p = q), ∃ φ : ((Scheme.Modules.pullback π).obj E₁ ⊞ (Scheme.Modules.pullback π).obj E₂) ≅ (Scheme.Modules.pullback π).obj (E₁ ⊞ E₂), ((h₁.pull π hπ).orthSum (h₂.pull π hπ)).IsIsometry ((h₁.orthSum h₂).pull π hπ) φ := by
  intro k _ X Y p q E₁ E₂ r s h₁ h₂ π hπ
  have := Limits.preservesBinaryBiproduct_of_preservesBinaryCoproduct (Scheme.Modules.pullback π)
    (X := E₁) (Y := E₂)
  refine ⟨((Scheme.Modules.pullback π).mapBiprod E₁ E₂).symm, ?_⟩
  refine (isIsometry_iff _).2 (VMetric.ext (funext fun σ => PullPull.eq_map_of_frames _ fun z => ?_))
  obtain ⟨c, hc⟩ : ∃ c : Chart (E₁ ⊞ E₂) (r + s), PtsOver.map π hπ _ z ∈ ptsIn p σ c.U :=
    ⟨_, (h₁.orthSum h₂).isVB.mem_pick _⟩
  refine ⟨(Chart.pull c (h₁.orthSum h₂).isVB π).map ((Scheme.Modules.pullback π).mapBiprod E₁ E₂), hc, ?_⟩
  have hz : z ∈ ptsIn q σ (π ⁻¹ᵁ c.U) := hc
  have e₀ (a : Fin (r + s)) : (((Chart.pull c (h₁.orthSum h₂).isVB π).map
      ((Scheme.Modules.pullback π).mapBiprod E₁ E₂)).map
      ((Scheme.Modules.pullback π).mapBiprod E₁ E₂).symm).e a =
      pullbackSections π (E₁ ⊞ E₂) le_rfl (c.e a) :=
    congr(($(((Scheme.Modules.pullback π).mapBiprod E₁ E₂).hom_inv_id)).app (π ⁻¹ᵁ c.U)
      (pullbackSections π (E₁ ⊞ E₂) le_rfl (c.e a)))
  have f₁ : ((Scheme.Modules.pullback π).mapBiprod E₁ E₂).hom ≫ Limits.biprod.fst =
      (Scheme.Modules.pullback π).map Limits.biprod.fst :=
    (congrArg (· ≫ _) (Functor.mapBiprod_hom _ _ _)).trans (Limits.biprod.lift_fst _ _)
  have f₂ : ((Scheme.Modules.pullback π).mapBiprod E₁ E₂).hom ≫ Limits.biprod.snd =
      (Scheme.Modules.pullback π).map Limits.biprod.snd :=
    (congrArg (· ≫ _) (Functor.mapBiprod_hom _ _ _)).trans (Limits.biprod.lift_snd _ _)
  have e₁ (a : Fin (r + s)) : (Limits.biprod.fst : (Scheme.Modules.pullback π).obj E₁ ⊞
      (Scheme.Modules.pullback π).obj E₂ ⟶ (Scheme.Modules.pullback π).obj E₁).app (π ⁻¹ᵁ c.U)
      (((Chart.pull c (h₁.orthSum h₂).isVB π).map
        ((Scheme.Modules.pullback π).mapBiprod E₁ E₂)).e a) =
      pullbackSections π E₁ le_rfl ((Limits.biprod.fst : E₁ ⊞ E₂ ⟶ E₁).app c.U (c.e a)) :=
    Eq.trans congr(($f₁).app (π ⁻¹ᵁ c.U) (pullbackSections π (E₁ ⊞ E₂) le_rfl (c.e a)))
      (QCoh.pullback_map_app_pullbackSections π _ le_rfl _)
  have e₂ (a : Fin (r + s)) : (Limits.biprod.snd : (Scheme.Modules.pullback π).obj E₁ ⊞
      (Scheme.Modules.pullback π).obj E₂ ⟶ (Scheme.Modules.pullback π).obj E₂).app (π ⁻¹ᵁ c.U)
      (((Chart.pull c (h₁.orthSum h₂).isVB π).map
        ((Scheme.Modules.pullback π).mapBiprod E₁ E₂)).e a) =
      pullbackSections π E₂ le_rfl ((Limits.biprod.snd : E₁ ⊞ E₂ ⟶ E₂).app c.U (c.e a)) :=
    Eq.trans congr(($f₂).app (π ⁻¹ᵁ c.U) (pullbackSections π (E₁ ⊞ E₂) le_rfl (c.e a)))
      (QCoh.pullback_map_app_pullbackSections π _ le_rfl _)
  refine Matrix.ext fun a b => ?_
  refine (Met.form_frame _ _ (by exact hz) a b).symm.trans ?_
  refine Eq.trans ?_ (Met.form_frame _ _ (by exact hz) a b)
  refine (congrArg₂ (fun s t => (((h₁.orthSum h₂).pull π hπ).met σ).form s t z)
    (e₀ a) (e₀ b)).trans ?_
  refine (((h₁.orthSum h₂).met σ).form_pull π hπ _ _ le_rfl hz).trans ?_
  refine (isOrthSum_orthSum h₁ h₂ σ c.U _ _ _ hc).trans ?_
  refine Eq.trans ?_ (isOrthSum_orthSum (h₁.pull π hπ) (h₂.pull π hπ) σ _ _ _ z hz).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · exact ((h₁.met σ).form_pull π hπ _ _ le_rfl hz).symm.trans
      (congrArg₂ (fun s t => ((h₁.pull π hπ).met σ).form s t z) (e₁ a) (e₁ b)).symm
  · exact ((h₂.met σ).form_pull π hπ _ _ le_rfl hz).symm.trans
      (congrArg₂ (fun s t => ((h₂.pull π hπ).met σ).form s t z) (e₂ a) (e₂ b)).symm
end GlobalTheory.VMetric
