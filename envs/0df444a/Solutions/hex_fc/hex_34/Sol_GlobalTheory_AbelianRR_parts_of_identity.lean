-- Prove2me | solution 1 for GlobalTheory.AbelianRR.parts_of_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:40:52.089352+00:00
-- url     : https://prove2.me/submissions/6d33b27c-d1ab-4328-949f-02a4ac1155ad

import Mathlib
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_1f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveArithmeticKaehlerFormStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSecondChernDualBundleStatement
import Definitions.hex_62.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeSecondChernFlagStatement
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormFromChartsStatement
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormPullbackClosedStatement
import Definitions.hex_86.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclicStatement
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFibreMetricStatement
import Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquationStatement
import Definitions.hex_47.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqOfExactRealFormCurveStatement
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuousStatement
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPullbackHermitianIsometryStatement
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualIsometricDualDetStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsL2MetOfIsL2OnUnifChartStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealZeroFormEqSmoothFunctionStatement
import Definitions.hex_a8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIsTopFormCurveStatement
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveFormStatement
import Definitions.hex_fb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZeroStatement
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCharacterLineBundleExpStatement
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToddPartLowDegreeStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharClassGradedDegreeStatement
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveChernPartOmC1Statement
import Definitions.hex_7b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArakelovFormMulFunctionStatement
import Definitions.hex_79.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianOfQuoted
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_AbelianRR_parts_eq
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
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
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.AbelianRR
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {D : ℕ}
namespace GlobalTheory.AbelianRR
theorem _root_.solution {A : Type} [CommRing A] [Algebra ℚ A] (gr : ℕ → Submodule ℚ A) [GradedAlgebra gr]
    (hb : ∀ j, 2 < j → gr j = ⊥) {m₁ m₂ α β x d w y₀ y₁ y₂ : A} (hm₁ : m₁ ∈ gr 1) (hm₂ : m₂ ∈ gr 2) (hα : α ∈ gr 1)
    (hβ : β ∈ gr 2) (hx : x ∈ gr 1) (hd : d ∈ gr 2) (hw : w ∈ gr 2) (h₀ : y₀ ∈ gr 0) (h₁ : y₁ ∈ gr 1) (h₂ : y₂ ∈ gr 2)
    (e : 1 + m₁ + m₂ - (α + β) = (1 + x + d) * (1 - w) * (y₀ + y₁ + y₂)) :
    m₁ - α = y₁ + x ∧ m₂ - β = y₂ + x * y₁ + d - w := by
  have z {i j : ℕ} {a b : A} (ha : a ∈ gr i) (hb' : b ∈ gr j) (hij : 2 < i + j) : a * b = 0 := by
    have := SetLike.mul_mem_graded ha hb'
    rwa [hb _ hij, Submodule.mem_bot] at this
  have hdw := sub_mem hd hw
  obtain ⟨e₀, e₁, e₂⟩ := parts_eq gr (SetLike.one_mem_graded gr) (sub_mem hm₁ hα) (sub_mem hm₂ hβ) h₀
    (add_mem h₁ (SetLike.mul_mem_graded hx h₀))
    (add_mem (add_mem h₂ (SetLike.mul_mem_graded hx h₁)) (SetLike.mul_mem_graded hdw h₀))
    (by
      linear_combination e - (y₀ + y₁ + y₂) * z hx hw (by decide) - (y₀ + y₁ + y₂) * z hd hw (by decide) +
        z hx h₂ (by decide) + z hdw h₁ (by decide) + z hdw h₂ (by decide))
  subst e₀
  exact ⟨by linear_combination e₁, by linear_combination e₂⟩
end GlobalTheory.AbelianRR
