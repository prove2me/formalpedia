-- Prove2me | solution 1 for GlobalTheory.DualGrLine.icls_det_restrict_annih
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:33:03.290449+00:00
-- url     : https://prove2.me/submissions/28c4b744-3ba1-4c70-b9bd-b39a43eceac5

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnSeqShortExact
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_21.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometric
import Definitions.hex_49.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometric
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_DualGrLine_isometric_dual_det
import Theorems.hex_39.hex_76.Thm_GlobalTheory_DualGrLine_quot_dual_eq
import Theorems.hex_2d.hex_a5.Thm_GlobalTheory_DualGrLine_isometric_det_of_eq
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_HermLB_icls_dual
import Theorems.hex_c8.hex_71.Thm_GlobalTheory_HermLB_icls_tens
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_22.hex_c0.Thm_GlobalTheory_VMetric_isometric_det_tens_det
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualGrLine
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
variable {F E : X.Modules} (ι : F ⟶ E) [Epi (dualMap ι)]
variable {ι}
namespace GlobalTheory.DualGrLine
theorem _root_.solution {a b n : ℕ} (hn : a + b = n) (h : VMetric p E n) (H : h.IsCInf)
    (hι : IsSubbundle ι) (hF : IsVB F b) (hK : IsVB (kernel (dualMap ι)) a)
    (hKs : IsSubbundle (kernel.ι (dualMap ι))) :
    (VMetric.det (H.dual.restrict hKs hK)).icls =
      (VMetric.det (H.restrict hι hF)).icls - (VMetric.det H).icls := by
  subst hn
  have e₁ := VMetric.isometric_det_tens_det k X p (annihSeq ι) a b h.dual H.dual
    (annihSeq_shortExact ι) hK hF.dual hKs
  have e₂ := isometric_det_of_eq (H.dual.quot (annihSeq_shortExact ι) hK hF.dual)
    (H.restrict hι hF).dual (quot_dual_eq h hι hF hK)
  have e₃ := HermLB.icls_eq_iff.2 (isometric_dual_det (H.restrict hι hF))
  have e₄ := HermLB.icls_eq_iff.2 (isometric_dual_det H)
  have e₅ := HermLB.icls_eq_iff.2 e₁
  have e₆ := HermLB.icls_eq_iff.2 e₂
  rw [HermLB.icls_tens] at e₅
  rw [HermLB.icls_dual] at e₃ e₄
  rw [e₆, ← e₃, ← e₄] at e₅
  rw [sub_eq_add_neg, ← e₅]
  abel
end GlobalTheory.DualGrLine
