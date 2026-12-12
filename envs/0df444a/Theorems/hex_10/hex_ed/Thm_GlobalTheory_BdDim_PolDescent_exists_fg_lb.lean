-- Prove2me | Theorems.hex_10.hex_ed.Thm_GlobalTheory_BdDim_PolDescent_exists_fg_lb
-- name    : GlobalTheory.BdDim.PolDescent.exists_fg_lb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:22.781987+00:00
-- url     : https://prove2.me/theorems/10edcbb6-854c-5e16-9dab-3040ae6f4a27
-- title:
--   Pol Descent: exists fg lb
-- statement:
--   The Pol Descent construction uses the exists fg lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianFibreDescendsAlgClosed.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianFibreDescendsAlgClosed.lean#L31-L48

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescentSmoothDimension
import Definitions.hex_92.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFieldExtensionBaseChange
import Definitions.hex_33.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RigidifiedSymmetricKernelTrivialDescendFieldExt
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationSpreadFromGenericFibre
import Definitions.hex_07.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricSpreadOutLineBundleAbelianScheme
import Definitions.hex_c3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsKernelPolarisationTrivialSpreadLocalisatio
import Definitions.hex_23.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAlgHomOfFiniteTypeOfIsAlgClosed
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFibreDescendsAlgClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_67.hex_6f.Thm_GlobalTheory_LBDescent_exists_fg_lb
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.BdDim.PolDescent
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.BdDim.PolDescent.exists_fg_lb {k₀ k : Type} [CommRing k₀] [CommRing k] [Algebra k₀ k] {X X₀ : Scheme.{0}} {f : X ⟶ Sp k}
    {f₀ : X₀ ⟶ Sp k₀} {π : X ⟶ X₀} [QuasiCompact f₀] [QuasiSeparated f₀]
    (H : IsPullback π f f₀ (spMap (algebraMap k₀ k))) {L : LB X} (hL : L.IsLB) :
    ∃ (s : Finset k) (M : LB (pullback f₀ (spMap (algebraMap k₀ (Algebra.adjoin k₀ (s : Set k))))))
      (j : X ⟶ pullback f₀ (spMap (algebraMap k₀ (Algebra.adjoin k₀ (s : Set k))))),
      M.IsLB ∧ LBIso L (M.pull j) ∧ j ≫ pullback.fst _ _ = π ∧
        j ≫ pullback.snd _ _ = f ≫ spMap (Algebra.adjoin k₀ (s : Set k)).val.toRingHom := by sorry
