-- Prove2me | solution 1 for GlobalTheory.Desc.Spread.smooth_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:49.101652+00:00
-- url     : https://prove2.me/submissions/16ba2dfc-2ed3-44f3-9b37-99abfc875a67

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_60.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPt
import Definitions.hex_cb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalSchemeStatement
import Definitions.hex_04.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenOfSaturatedLocalSchemeBaseChangeStatement
import Definitions.hex_a1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfOpenBaseChangeEqPreimageStatement
import Definitions.hex_51.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAwayOfAtPrimeStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothNhdsOfSmoothOverLocalSchemeStatement
import Definitions.hex_fb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpUnitsAndInversesAgreeOfLawsAgreeStatement
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGrpLawAgreesWithAbelianSchemeLawStatement
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFiniteTypeNearGenerisationOfPointStatement
import Definitions.hex_46.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMorphismToLocalSchemeStatement
import Definitions.hex_14.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadMorphismBasicOpenAgreeFlatStatement
import Definitions.hex_73.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjOfLawUnitInverseAgreeAwayStatement
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSmoothGroupOverNbhd
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.Spread
namespace GlobalTheory.Desc.Spread
theorem _root_.solution {P S : Scheme.{0}} (p : P ⟶ S) (V : P.Opens)
    (h : ∀ z ∈ V, ∃ W : P.Opens, z ∈ W ∧ Smooth (W.ι ≫ p)) : Smooth (V.ι ≫ p) := by
  choose W hW hs using h
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (fun z : V => V.ι ⁻¹ᵁ W z.1 z.2) ?_ fun z => ?_
  · rw [eq_top_iff]
    intro z _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨z, hW z.1 z.2⟩
  · have := hs z.1 z.2
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    infer_instance
end GlobalTheory.Desc.Spread
