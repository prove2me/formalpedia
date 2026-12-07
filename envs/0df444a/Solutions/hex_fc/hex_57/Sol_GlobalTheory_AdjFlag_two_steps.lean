-- Prove2me | solution 1 for GlobalTheory.AdjFlag.two_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:10.608655+00:00
-- url     : https://prove2.me/submissions/1386f54b-ff7d-4ef0-ab34-0eb5271f39df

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
import Theorems.hex_c3.hex_9b.Thm_GlobalTheory_AdjFlag_rank_two
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_AdjFlag_isSelfInter_congr
import Theorems.hex_ef.hex_e7.Thm_GlobalTheory_AdjFlag_three_step
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f6.hex_1c.Thm_GlobalTheory_T_exists_shortExact_of_composition
import Theorems.hex_6f.hex_9d.Thm_GlobalTheory_VBExt_isVB_and_cls_det_of_shortExact
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
variable [IsIntegral X] {A B V : X.Modules} {u : A ⟶ B} {q₂ : B ⟶ V} {w₂ : u ≫ q₂ = 0}
  (hS₂ : (ShortComplex.mk u q₂ w₂).ShortExact) {n : ℕ} (hA : IsVB A n) (hV : IsVB V (1 + 1))
  {h : VMetric p B (n + 1 + 1)} (H : h.IsCInf)
  {M L Q : X.Modules} {f : A ⟶ M} {g : M ⟶ B} {q₀ : M ⟶ L} {q₁ : B ⟶ Q} {w₀ : f ≫ q₀ = 0}
  {w₁ : g ≫ q₁ = 0} (hS₀ : (ShortComplex.mk f q₀ w₀).ShortExact)
  (hS₁ : (ShortComplex.mk g q₁ w₁).ShortExact) (hM : IsVB M (n + 1)) (hL : IsVB L 1)
  (hQ : IsVB Q 1) (hg : IsSubbundle g)
variable {M' L' Q' : X.Modules} {f' : A ⟶ M'} {g' : M' ⟶ B} {q₀' : M' ⟶ L'} {q₁' : B ⟶ Q'}
  {w₀' : f' ≫ q₀' = 0} {w₁' : g' ≫ q₁' = 0} (hS₀' : (ShortComplex.mk f' q₀' w₀').ShortExact)
  (hS₁' : (ShortComplex.mk g' q₁' w₁').ShortExact) (hM' : IsVB M' (n + 1)) (hL' : IsVB L' 1)
  (hQ' : IsVB Q' 1) (hg' : IsSubbundle g')
namespace GlobalTheory.AdjFlag
theorem _root_.solution (hC : Published.ArCalc) (hX : IsRegSurf p) (hu : f ≫ g = f' ≫ g') {x y x' y' : ℝ}
    (hx : (VMetric.det (VMetric.IsCInf.quot (S := .mk f q₀ w₀) hS₀ hA hL
      (H.restrict hg hM))).IsSelfInter x)
    (hy : (VMetric.det (VMetric.IsCInf.quot (S := .mk g q₁ w₁) hS₁ hM hQ H)).IsSelfInter y)
    (hx' : (VMetric.det (VMetric.IsCInf.quot (S := .mk f' q₀' w₀') hS₀' hA hL'
      (H.restrict hg' hM'))).IsSelfInter x')
    (hy' : (VMetric.det (VMetric.IsCInf.quot (S := .mk g' q₁' w₁') hS₁' hM' hQ' H)).IsSelfInter y') :
    x + y - (VMetric.bcInt (S := .mk f q₀ w₀) (h.restrict hg hM) hS₀ hA hL +
        VMetric.bcInt (S := .mk g q₁ w₁) h hS₁ hM hQ) =
      x' + y' - (VMetric.bcInt (S := .mk f' q₀' w₀') (h.restrict hg' hM') hS₀' hA hL' +
        VMetric.bcInt (S := .mk g' q₁' w₁') h hS₁' hM' hQ') := by
  have m₀ : Mono f := hS₀.mono_f
  have m₁ : Mono g := hS₁.mono_f
  have hS₂ : (ShortComplex.mk (f ≫ g) _ (Limits.cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hV : IsVB (Limits.cokernel (f ≫ g)) (1 + 1) := by
    obtain ⟨l, m, w₃, hS₃, -⟩ := T.exists_shortExact_of_composition X A M B L Q _ f g _ q₀ q₁ _ w₀ w₁ _ hS₀ hS₁ hS₂ rfl
    exact (VBExt.isVB_and_cls_det_of_shortExact X _ 1 1 hS₃ hL hQ).1
  obtain ⟨l, m, w₃, hS₃, hl, e₁, e₂, e₃⟩ := three_step hS₂ hA hV H hS₀ hS₁ hM hL hQ hg hX rfl
  obtain ⟨l', m', w₃', hS₃', hl', e₁', e₂', e₃'⟩ :=
    three_step hS₂ hA hV H hS₀' hS₁' hM' hL' hQ' hg' hX hu.symm
  have HV := VMetric.IsCInf.quot (S := .mk (f ≫ g) _ (Limits.cokernel.condition _)) (r := n)
    (s := 1 + 1) hS₂ hA hV H
  have aux {a a' b c c' d d' : ℝ} (e : d = b + c) (e' : d' = b + c') (k : a - c = a' - c') :
      a - d = a' - d' := by linarith
  exact aux e₃ e₃' (rank_two hS₃ hS₃' hL hQ hL' hQ' hl hl' HV hC hX (isSelfInter_congr e₁ hx)
    (isSelfInter_congr e₂ hy) (isSelfInter_congr e₁' hx') (isSelfInter_congr e₂' hy'))
end GlobalTheory.AdjFlag
