-- Prove2me | solution 1 for GlobalTheory.TwoLat.form_app_of_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:47:10.737657+00:00
-- url     : https://prove2.me/submissions/5f836037-1f9d-42b9-979b-0bfef9f5f972

import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_af.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagGradedIsometric
import Definitions.hex_21.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometric
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_16.hex_98.Thm_Formalism_L2_Pj_gram_eq
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_48.hex_c1.Thm_GlobalTheory_CuspBasis_form_eq
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_e2.hex_0a.Thm_GlobalTheory_HermSign_gram_eq
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_Inertia_gram_eq
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_Met_IsConj_form_eq
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_c8.hex_d9.Thm_GlobalTheory_OneSpace_gram_eq
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_Published_gram_eq
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_ShFam_IsHodgeFrame_gram_eq
import Theorems.hex_cb.hex_9d.Thm_GlobalTheory_SharpWeil_form_eq
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_fd.hex_af.Thm_GlobalTheory_UnitFrame_gram_eq
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_29.hex_9c.Thm_PIW_FdPA_gram_eq
import Theorems.hex_0f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_eq
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.VBExt (AdaptedChart)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.TwoLat
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.TwoLat
theorem _root_.solution {E E' : X.Modules} {r r' : ℕ} {h : Met p σ E r} {h' : Met p σ E' r'} {u : E ⟶ E'}
    (c : Chart E r) {y : CxPts p σ} (hc : y ∈ ptsIn p σ c.U) (e : h'.gram (fun a => u.app c.U (c.e a)) y = h.G c y)
    {V : X.Opens} (s t : Γ(E, V)) (hy : y ∈ ptsIn p σ V) : h'.form (u.app V s) (u.app V t) y = h.form s t y := by
  have h₀ := h'.isVB.mem_pick y
  rw [h.form_eq c hc _ _ hy, h'.form_eq _ h₀ _ _ hy, Chart.crd_app _ c u s hy hc, Chart.crd_app _ c u t hy hc,
    ← form_chg, ← h'.gram_eq _ h₀ _ hc, e]
end GlobalTheory.TwoLat
