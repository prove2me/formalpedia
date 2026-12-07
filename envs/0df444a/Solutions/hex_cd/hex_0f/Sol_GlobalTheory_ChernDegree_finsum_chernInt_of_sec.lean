-- Prove2me | solution 1 for GlobalTheory.ChernDegree.finsum_chernInt_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:57.404784+00:00
-- url     : https://prove2.me/submissions/6afe3623-1078-442f-91f3-312d94d9f2e8

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_c2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapEqOfMemPtsIn
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExceptional
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurveStatement
import Definitions.hex_77.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveSingularPointsFiniteStatement
import Definitions.hex_4f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPointsStatement
import Definitions.hex_f2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundleStatement
import Definitions.hex_4a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationArithmeticCurveStatement
import Definitions.hex_30.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCurveSmoothNearPointStatement
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackFiniteStatement
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmoothStatement
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOrderSumStatement
import Definitions.hex_85.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSumStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointSumOverResiduesStatement
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Theorems.hex_8b.hex_bb.Thm_GlobalTheory_IsArithVar_finite_emb
import Theorems.hex_aa.hex_19.Thm_GlobalTheory_T_chern_integral_eq_order_sum
import Theorems.hex_41.hex_1a.Thm_GlobalTheory_T_complex_point_sum_over_residues
import Theorems.hex_dd.hex_42.Thm_GlobalTheory_T_rational_degree_eq_order_sum
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_T_rational_fibre_projective_curve
import Theorems.hex_20.hex_94.Thm_GlobalTheory_secOrd_eq_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.CechPic (cls)
open GlobalTheory.LB (toMod)
open Limits (cokernel IsZero)
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ChernDegree
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
open ReciprocityTheory.AnForm.M
variable {A B : LB X}
variable [IsIntegral X]
namespace GlobalTheory.ChernDegree
theorem _root_.solution (hX : IsArithVar p 1) (hs : GenSmooth p 1) (hB : B.IsLB)
    {φ : ∀ σ, Weight p σ B} (h : ∀ σ, (φ σ).IsCInf) (s : B.Sec)
    (h0 : genericPoint X ∈ nonzeroLocus s) :
    ∑ᶠ σ, (φ σ).chernInt 1 univ (fun _ => 1) = ratDeg p B := by
  have := hX.finite_emb
  obtain ⟨S, h₁, h₂, h₃⟩ := GlobalTheory.T.rational_degree_eq_order_sum k X p (GlobalTheory.T.rational_fibre_projective_curve k X p hX) B hB s h0
  rw [finsum_congr fun σ => GlobalTheory.T.chern_integral_eq_order_sum k X p hX σ (hs σ) B (φ σ) (h σ) s h0,
    GlobalTheory.T.complex_point_sum_over_residues k X p S (fun x => (secOrd hB s x : ℝ)) h₂ fun x hx hm => h₁ x hx fun h' =>
      hm (by rw [secOrd_eq_zero hB h', Nat.cast_zero]), h₃]
  push_cast
  rfl
end GlobalTheory.ChernDegree
