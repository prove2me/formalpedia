-- Prove2me | Theorems.hex_0e.hex_51.Thm_GlobalTheory_ProdUnifExists_secScal_box
-- name    : GlobalTheory.ProdUnifExists.secScal_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:06.395885+00:00
-- url     : https://prove2.me/theorems/0e51a00b-5e87-5045-a28c-c48060f543a4
-- title:
--   Prod Unif Exists: sec Scal box
-- statement:
--   The Prod Unif Exists construction uses the sec Scal box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationProductOfUniformisedGroups.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationProductOfUniformisedGroups.lean#L65-L86

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Definitions.hex_5e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExternalTensorRigidifiedCubicalProductStatement
import Definitions.hex_d0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreProductSumPolarisedAbelianVariStatement
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionProductOverThickeningOfSumDataStatement
import Definitions.hex_36.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TMulOfBox
import Definitions.hex_16.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdUnit
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmCharHom
import Definitions.hex_cc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingBoxProductOfRestrictedIsosStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigAlongBox
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastLast
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatBox
import Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
import Definitions.hex_0a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegenerationStatement
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegenerationStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionModIdealPowBoxProductEqBoxProductStatement
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDimTensor
import Definitions.hex_09.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamDimOfExpBij
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpBijOfBasisCard
import Definitions.hex_5f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroups
import Theorems.hex_6c.hex_17.Thm_GlobalTheory_BoxFamScalar_secScal_box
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnifExists
open GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {X X₁ X₂ : Scheme.{0}} {M : LB X} {M₁ : LB X₁} {M₂ : LB X₂} {f₁ : X ⟶ X₁} {f₂ : X ⟶ X₂}
  {K : Type} [Fintype K] {ε : K → ℤ} {Y Y₁ Y₂ W W₁ W₂ : Scheme.{0}}
  {φ : K → (Y ⟶ X)} {φ₁ : K → (Y₁ ⟶ X₁)} {φ₂ : K → (Y₂ ⟶ X₂)} {ψ : K → (W ⟶ X)} {ψ₁ : K → (W₁ ⟶ X₁)}
  {ψ₂ : K → (W₂ ⟶ X₂)} {ρ₁ : Y ⟶ Y₁} {ρ₂ : Y ⟶ Y₂} {σ₁ : W ⟶ W₁} {σ₂ : W ⟶ W₂} {h : Y ⟶ W} {h₁ : Y₁ ⟶ W₁}
  {h₂ : Y₂ ⟶ W₂}

theorem GlobalTheory.ProdUnifExists.secScal_box (hM : M.IsLB) (hM₁ : M₁.IsLB) (hM₂ : M₂.IsLB) {w : LB.Iso M (extLB M₁ M₂ f₁ f₂)}
    (e : ∀ a, h ≫ ψ a = φ a) (e₁ : h ≫ σ₁ = ρ₁ ≫ h₁) (e₂ : h ≫ σ₂ = ρ₂ ≫ h₂)
    {s : LB.Sec (LB.LinComb M φ ε)} {s₁ : LB.Sec (LB.LinComb M₁ φ₁ ε)} {s₂ : LB.Sec (LB.LinComb M₂ φ₂ ε)}
    {t : LB.Sec (LB.LinComb M ψ ε)} {t₁ : LB.Sec (LB.LinComb M₁ ψ₁ ε)} {t₂ : LB.Sec (LB.LinComb M₂ ψ₂ ε)}
    (Hs : IsBoxSec w ρ₁ ρ₂ s s₁ s₂) (Ht : IsBoxSec w σ₁ σ₂ t t₁ t₂)
    {R : Type} [CommRing R] {π : Y ⟶ Sp R} {π₁ : Y₁ ⟶ Sp R} {π₂ : Y₂ ⟶ Sp R} (c₁ : ρ₁ ≫ π₁ = π) (c₂ : ρ₂ ≫ π₂ = π)
    {r₁ r₂ : R} (H₁ : GeneratorPullback.SecScal M₁ φ₁ ε s₁ ψ₁ ε t₁ h₁ (scal π₁ r₁))
    (H₂ : GeneratorPullback.SecScal M₂ φ₂ ε s₂ ψ₂ ε t₂ h₂ (scal π₂ r₂)) :
    GeneratorPullback.SecScal M φ ε s ψ ε t h (scal π (r₁ * r₂)) := by sorry
