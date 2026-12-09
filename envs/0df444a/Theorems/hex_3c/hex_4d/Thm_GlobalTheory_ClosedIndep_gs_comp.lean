-- Prove2me | Theorems.hex_3c.hex_4d.Thm_GlobalTheory_ClosedIndep_gs_comp
-- name    : GlobalTheory.ClosedIndep.gs_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:48:32.334981+00:00
-- url     : https://prove2.me/theorems/3c4d6da4-afae-5647-a571-1c99b1f0ed3d
-- title:
--   Closed Indep: gs comp
-- statement:
--   The Closed Indep construction uses the gs comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionConstantTermIndependent.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionConstantTermIndependent.lean#L17-L26

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_7e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionConstantTermIndependent
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_ExpUniq_gs_comp
import Theorems.hex_1b.hex_19.Thm_GlobalTheory_FrameCmp_gs_comp
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_FramePull_gs_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LiftTest_gs_comp
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_LinDescent_gs_comp
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_MulSplit_gs_comp
import Theorems.hex_f8.hex_09.Thm_GlobalTheory_OneBasis_TabMap_gs_comp
import Theorems.hex_ce.hex_50.Thm_GlobalTheory_OneBasis_ThMove_gs_comp
import Theorems.hex_2c.hex_2f.Thm_GlobalTheory_PushInv_gs_comp
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_SecMove_gs_comp
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_SecRingIso_gs_comp
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_UU_IntExp_gs_comp
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_ZH_PolAgree_gs_comp
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_ZJ_OmTest_gs_comp
import Theorems.hex_5a.hex_2b.Thm_GlobalTheory_ZJ_TestNorm_gs_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ClosedIndep
open GlobalTheory.FieldBaseChange
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.ClosedIndep.gs_comp (ψ : Z ⟶ Y) (r : Y ⟶ X) (y : Z) (W : X.Opens) (a : Γ(X, W)) :
    gs (ψ ≫ r) y W a = (ψ.stalkMap y).hom (gs r (ψ y) W a) := by sorry
