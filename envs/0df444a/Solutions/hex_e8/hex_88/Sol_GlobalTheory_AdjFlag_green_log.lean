-- Prove2me | solution 1 for GlobalTheory.AdjFlag.green_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:55:42.746532+00:00
-- url     : https://prove2.me/submissions/aa8605a3-4e5d-49bc-88d6-21a3bc61b643

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_d4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentRefl
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombUnitOne
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsOffOpenFinite
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLogStatement
import Definitions.hex_0c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSqStatement
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBoundStatement
import Definitions.hex_7b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunctionStatement
import Definitions.hex_e8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMetricNormProductFormulaStatement
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupportStatement
import Definitions.hex_b5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocusStatement
import Definitions.hex_24.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfEqualSublinesShortExactStatement
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometricStatement
import Definitions.hex_9d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometryStatement
import Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsoIsometricStatement
import Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortExactOfCompositionStatement
import Definitions.hex_f2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactCompositionCompatibilityStatement
import Definitions.hex_f0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactCompositionMetricCompatStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2EqOfAdjacent
import Theorems.hex_a8.hex_75.Thm_GlobalTheory_AdjFlag_total_add_sub
import Theorems.hex_b1.hex_01.Thm_GlobalTheory_AdjFlag_form_frame_pos
import Theorems.hex_67.hex_21.Thm_GlobalTheory_AdjFlag_exists_frames
import Theorems.hex_47.hex_61.Thm_GlobalTheory_AdjFlag_div_eq_one_sub
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_CurveDens_IsDens_sub
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_CurveDens_chernPart_eq
import Theorems.hex_50.hex_f1.Thm_GlobalTheory_CurveDens_isDens_bcDens
import Theorems.hex_80.hex_c5.Thm_GlobalTheory_CurveDens_total_bcDens
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_2a.hex_a2.Thm_GlobalTheory_HermLB_Isometric_chernPart_eq
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_7d.hex_18.Thm_GlobalTheory_T_chernDens_detWeight_eq_neg_levi_log
import Theorems.hex_8d.hex_c7.Thm_GlobalTheory_T_density_inequality_log_one_sub_cosSq
import Theorems.hex_88.hex_5a.Thm_GlobalTheory_T_exists_continuous_cosSq_angle_function
import Theorems.hex_85.hex_3b.Thm_GlobalTheory_T_line_pair_extension_cosSq_bound
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.AdjFlag
open GlobalTheory.ArInt
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
variable {V L Q L' Q' : X.Modules} {l : L ⟶ V} {m : V ⟶ Q} {w : l ≫ m = 0}
  {l' : L' ⟶ V} {m' : V ⟶ Q'} {w' : l' ≫ m' = 0} (hS : (ShortComplex.mk l m w).ShortExact)
  (hS' : (ShortComplex.mk l' m' w').ShortExact) (hL : IsVB L 1) (hQ : IsVB Q 1) (hL' : IsVB L' 1)
  (hQ' : IsVB Q' 1) (hl : IsSubbundle l) (hl' : IsSubbundle l')
namespace GlobalTheory.AdjFlag
theorem _root_.solution [CompactSpace (CxPts p σ)] [T2Space (CxPts p σ)]
    [SecondCountableTopology (CxPts p σ)] (hR : Nonempty (AnRead p σ 1)) (h : Met p σ V (1 + 1))
    (H : h.IsCInf) {S : Set (CxPts p σ)} (ho : IsOpen S) (hf : Sᶜ.Finite) {f : CxPts p σ → ℝ}
    (hn : ∀ y ∈ S, ∀ (U : X.Opens) (t : Γ(L', U)), (IsFrame fun _ : Fin 1 => t) → y ∈ ptsIn p σ U →
      0 < ((Met.quot (S := .mk l m w) h hS hL hQ).form ((l' ≫ m).app U t) ((l' ≫ m).app U t) y).re ∧
      f y = Real.log (((Met.quot (S := .mk l m w) h hS hL hQ).form ((l' ≫ m).app U t)
        ((l' ≫ m).app U t) y).re / ((h.restrict hl' hL').form t t y).re) / 2)
    (j₁ : (h.restrict hl hL).detWeight.ChernIntegrableOn 1 S f)
    (j₂ : (h.restrict hl' hL').detWeight.ChernIntegrableOn 1 S f) :
    2 * ((h.restrict hl hL).detWeight.chernInt 1 S f - (h.restrict hl' hL').detWeight.chernInt 1 S f) =
      (Met.bcMeas (S := .mk l m w) h hS hL hQ Set.univ).toReal -
        (Met.bcMeas (S := .mk l' m' w') h hS' hL' hQ' Set.univ).toReal := by
  obtain ⟨v, hv, hc, hb⟩ := T.exists_continuous_cosSq_angle_function k X p σ V L L' _ h l l' H hl hl' hL hL'
  have d₁ := isDens_bcDens (S := .mk l m w) hS hL hQ H
  have d₂ := isDens_bcDens (S := .mk l' m' w') hS' hL' hQ' H
  rw [Weight.ChernIntegrableOn, (chernPart_eq _).1, (chernPart_eq _).2] at j₁ j₂
  rw [← total_bcDens (S := .mk l m w) hS hL hQ H,
    ← total_bcDens (S := .mk l' m' w') hS' hL' hQ' H, ← (total_add_sub hR d₁ d₂).2,
    Weight.chernInt, Weight.chernInt, (chernPart_eq _).1, (chernPart_eq _).2,
    (chernPart_eq _).1, (chernPart_eq _).2]
  refine T.density_inequality_log_one_sub_cosSq k X p σ hR _ _ _ ((T.chernDens_detWeight_eq_neg_levi_log k X p σ).1 _ _ (H.restrict hl hL).detWeight)
    ((T.chernDens_detWeight_eq_neg_levi_log k X p σ).1 _ _ (H.restrict hl' hL').detWeight) (d₁.sub d₂) v f S hc hb ho hf
    (fun y hy => ?_) j₁.1 j₁.2 j₂.1 j₂.2
    (T.line_pair_extension_cosSq_bound k X p σ hR V L Q L' Q' l m w l' m' w' hS hS' hL hQ hL' hQ' hl hl' h H v hv)
  obtain ⟨U, t, t', ht, ht', hU⟩ := exists_frames hL hL' y
  obtain ⟨n₁, n₂⟩ := hn y hy U t' ht' hU
  have e := div_eq_one_sub hS hL hQ hL' hl hl' h hv ht ht' hU
  have := div_pos n₁ (form_frame_pos (h.restrict hl' hL') ht' hU)
  rw [e] at this n₂
  exact ⟨by linarith, n₂⟩
end GlobalTheory.AdjFlag
