-- Prove2me | solution 1 for GlobalTheory.Mix.int_update_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:55:20.599768+00:00
-- url     : https://prove2.me/submissions/b46cfbb9-1522-4631-be5a-f3a9da43c331

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormDensityUpdateTensorAddStatement
import Definitions.hex_54.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernIntegralAddOfDensityAddStatement
import Definitions.hex_44.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernIntegralAdditiveInFactor
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_65.hex_89.Thm_GlobalTheory_T_mixedChernFormDensity_update_tensor_add
import Theorems.hex_23.hex_5a.Thm_GlobalTheory_T_mixedChern_integral_add_of_density_add
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_Weight_SemiPos_tens
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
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
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
open GlobalTheory GlobalTheory.Mix
namespace GlobalTheory.Mix
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (σ : k →+* ℂ), IsProjOver p → ∀ (D : ℕ) (L : Fin D → MLine p σ) (i : Fin D) (A B : MLine p σ) (f : CxPts p σ → ℝ), Intg (Function.update L i A) f → Intg (Function.update L i B) f → Intg (Function.update L i (A.tens B)) f ∧ Mix.int (Function.update L i (A.tens B)) f = Mix.int (Function.update L i A) f + Mix.int (Function.update L i B) f := by
  intro k _ X p σ hp D L i A B f hA hB
  haveI : SecondCountableTopology (CxPts p σ) := CxPts.secondCountableTopology_of_isProjOver σ hp
  have h := GlobalTheory.T.mixedChern_integral_add_of_density_add k X p σ D _ _ _ (fun c => GlobalTheory.T.mixedChernFormDensity_update_tensor_add k X p σ D L i A B c) f
  exact ⟨h.1 hA hB, h.2 (h.1 hA hB) hA hB⟩
end GlobalTheory.Mix
