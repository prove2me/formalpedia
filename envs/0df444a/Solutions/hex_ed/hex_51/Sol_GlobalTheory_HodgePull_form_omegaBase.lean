-- Prove2me | solution 1 for GlobalTheory.HodgePull.form_omegaBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:10:13.849292+00:00
-- url     : https://prove2.me/submissions/0c5761f0-ccc1-483f-b402-300cb1522aa5

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Theorems.hex_aa.hex_ee.Thm_GlobalTheory_HodgePull_exists_dChart
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_HodgePull_exists_riemannData_pull
import Theorems.hex_01.hex_23.Thm_GlobalTheory_HodgePull_form_eq_of_frames
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
noncomputable section
open GlobalTheory GlobalTheory.HodgePull
open GlobalTheory.Points GlobalTheory.HermFrame
namespace GlobalTheory.HodgePull
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (Y : Scheme.{0}) (q : Y ⟶ Sp k) (π : Y ⟶ X) (hπ : π ≫ p = q) (P : PPAS X) (P' : PPAS Y) (φ : P'.A.left ⟶ P.A.left) (hφ : IsGrpPullback P'.A P.A π φ), P'.g = P.g → P'.IsPull P π φ → ∀ (t : ℝ) (h : VMetric p (LieVB.omega P.A) P.g) (h' : VMetric q (LieVB.omega P'.A) P'.g), P.IsDualRiemann t h → P'.IsDualRiemann t h' → ∀ (σ : k →+* ℂ) (U : Y.Opens) (s s' : Γ((Scheme.Modules.pullback π).obj (LieVB.omega P.A), U)), ∀ z ∈ ptsIn q σ U, (h'.met σ).form ((LieVB.omegaBase hφ).app U s) ((LieVB.omegaBase hφ).app U s') z = ((h.pull π hπ).met σ).form s s' z := by
  intro k _ X p Y q π hπ P P' φ hφ hg hpull t h h' H H' σ U s s' z hz
  obtain ⟨_, hc⟩ := hpull
  refine form_eq_of_frames hπ hg (h.met σ) (h'.met σ) (LieVB.omegaBase hφ) (fun z => ?_) s s' hz
  obtain ⟨c, W, hW, f, hy, hf⟩ := exists_dChart (σ := σ) P (PtsOver.map π hπ _ z)
  refine ⟨c, hy, fun a b => ?_⟩
  have hz' : z ∈ ptsIn q σ (π ⁻¹ᵁ c.U) := hy
  have hW' := Conormal.le_of_sq (LieVB.unitSec_comp hφ) hW (le_refl (π ⁻¹ᵁ c.U))
  obtain ⟨d'⟩ := (H' σ z).1
  obtain ⟨d, hd⟩ := exists_riemannData_pull hφ hg hc d' (t : ℂ)
  rw [hf a, hf b, LieVB.omegaBase_dUnit hφ hW le_rfl hW' le_rfl,
    LieVB.omegaBase_dUnit hφ hW le_rfl hW' le_rfl, Scheme.Hom.appLE_eq_app]
  exact ((H' σ z).2 d' _ _ hW' _ _ hz').trans
    ((hd W _ _).symm.trans ((H σ (PtsOver.map π hπ _ z)).2 d c.U W hW (f a) (f b) hy).symm)
end GlobalTheory.HodgePull
