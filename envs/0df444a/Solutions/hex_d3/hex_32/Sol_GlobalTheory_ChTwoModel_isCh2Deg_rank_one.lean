-- Prove2me | solution 1 for GlobalTheory.ChTwoModel.isCh2Deg_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:21.916249+00:00
-- url     : https://prove2.me/submissions/8a24f671-5bea-435a-9d88-a35a83b9e561

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometry
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_ChTwoModel_isometric_grLB
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_VMetric_isFlagCh2_rank_one
import Theorems.hex_67.hex_55.Thm_GlobalTheory_VMetric_isometric_det_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoModel
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.ChTwoModel
theorem _root_.solution (HC : Published.ArCalc) [IsIntegral X] (hX : IsRegSurf p) {E : X.Modules}
    {h : VMetric p E 1} (H : h.IsCInf) {a : ℝ} (ha : (VMetric.det H).IsSelfInter a) :
    h.IsCh2Deg (a / 2) := by
  refine ⟨⟨.self hX H (.ofRankOne h.isVB)⟩, fun M => (VMetric.isFlagCh2_rank_one _ _).2 ?_⟩
  have h₁ := (HC.2.2.2.2.1 k X M.Y p (M.ρ ≫ p) 1 hX.toIsArithVar M.reg.toIsArithVar M.ρ rfl
    M.generic M.finite).1 _ a ha
  have h₂ := ((VMetric.isometric_det_pull H M.ρ rfl).symm.trans
    (isometric_grLB M.cInf M.flag)).isSelfInter M.reg.toIsArithVar h₁
  convert h₂ using 1
  rw [RegCover.deg]
  ring
end GlobalTheory.ChTwoModel
