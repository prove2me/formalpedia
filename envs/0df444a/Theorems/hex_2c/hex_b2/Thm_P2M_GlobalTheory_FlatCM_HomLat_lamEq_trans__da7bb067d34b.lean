-- Prove2me | Theorems.hex_2c.hex_b2.Thm_P2M_GlobalTheory_FlatCM_HomLat_lamEq_trans__da7bb067d34b
-- name    : P2M_GlobalTheory_FlatCM_HomLat_lamEq_trans__da7bb067d34b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:52.343566+00:00
-- url     : https://prove2.me/theorems/2cb2d3f2-df31-5d93-bb57-f05f35fe381d
-- title:
--   P2 M Global Theory Flat CM Hom Lat lam Eq trans  da7bb067d34b: P2 M Global Theory Flat CM Hom Lat lam Eq trans  da7bb067d34b
-- statement:
--   The P2 M Global Theory Flat CM Hom Lat lam Eq trans  da7bb067d34b construction uses the P2 M Global Theory Flat CM Hom Lat lam Eq trans  da7bb067d34b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingLinearHomSpanGramForm.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingLinearHomSpanGramForm.lean#L35-L38

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_7a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGramMatricesCmUnitaryShimuraObject
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_d4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqOfLamEq
import Definitions.hex_29.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersActionInjectiveOnAbelianScheme
import Definitions.hex_10.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLamObjGoodOfCmObj
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLinearHomSpanGramForm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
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
open NumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat
variable {S : Scheme.{0}} {X Y A B C : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
  [GrpObj C] [IsCommMonObj C] {L : LB A.left} {M : LB B.left} {N : LB C.left}

theorem P2M_GlobalTheory_FlatCM_HomLat_lamEq_trans__da7bb067d34b (hL : L.IsLB) (hM : M.IsLB) (hN : N.IsLB) {f₁ : X ⟶ A} {f₂ : Y ⟶ A} {g₁ : X ⟶ B}
    {g₂ : Y ⟶ B} {k₁ : X ⟶ C} {k₂ : Y ⟶ C} (h : LamEq L f₁ f₂ M g₁ g₂) (h' : LamEq M g₁ g₂ N k₁ k₂) :
    LamEq L f₁ f₂ N k₁ k₂ := by sorry

alias «GlobalTheory».«FlatCM».«HomLat».«lamEq_trans'» := P2M_GlobalTheory_FlatCM_HomLat_lamEq_trans__da7bb067d34b
