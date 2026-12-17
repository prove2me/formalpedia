-- Prove2me | Theorems.hex_10.hex_b7.Thm_GlobalTheory_SiegLoc_TraitOrd_exists_compare
-- name    : GlobalTheory.SiegLoc.TraitOrd.exists_compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:49:47.742526+00:00
-- url     : https://prove2.me/theorems/10b79151-2811-51ec-b586-2547e53b4dd9
-- title:
--   Trait Ord: exists compare
-- statement:
--   The Trait Ord construction uses the exists compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L83-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L83-L115

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPoint
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_d3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialFormOnChartRing
import Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
import Definitions.hex_2f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftFiniteCoverStatement
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelPullbackDvrExtensionStatement
import Definitions.hex_2e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationDataNormalRingStatement
import Definitions.hex_5e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidifiedSymmetricLineBundleGroupPullbackStatement
import Definitions.hex_3e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibreStatement
import Definitions.hex_92.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformisationBaseChangeWithCoordinatesStatement
import Definitions.hex_7d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationLineBundleUnifIsoStatement
import Definitions.hex_dd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIsoStatement
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_BiextTriv_exists_compare
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_96.hex_60.Thm_GlobalTheory_KS_Square_exists_compare
import Theorems.hex_f7.hex_6f.Thm_GlobalTheory_RigidGeneric_exists_compare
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegLoc GlobalTheory.SiegLoc.TraitOrd
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {F : SFam g n ζ} {S : Scheme.{0}} {j : F.X ⟶ S} [IsOpenImmersion j]
  {G : Over S} [GrpObj G] {e : F.univ.A.left ⟶ G.left}

theorem GlobalTheory.SiegLoc.TraitOrd.exists_compare (hG : IsSemiAbelian G) (he : IsGrpPullback F.univ.A G j e) {R₁ R₂ V : Type}
    [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁] [CommRing R₂] [IsDomain R₂] [IsLocalRing R₂]
    [CommRing V] [IsDomain V] [IsLocalRing V] (hR₁ : IsCN R₁) (hR₂ : IsCN R₂) (hV : IsCN V)
    (ψ₁ : R₁ →+* V) (hψ₁ : IsLocalHom ψ₁) (ψ₂ : R₂ →+* V) (hψ₂ : IsLocalHom ψ₂)
    {ξ₁ : Sp R₁ ⟶ S} {G₁ : Over (Sp R₁)} [GrpObj G₁] [IsCommMonObj G₁] {π₁ : G₁.left ⟶ G.left}
    {D₁ : DegData R₁ (maximalIdeal R₁)} {A₁ : PolAV (Sp (FractionRing R₁))} {U₁ : Unif (maximalIdeal R₁) D₁ A₁ G₁}
    (hU₁ : IsUnifOf F j e ξ₁ π₁ U₁) (W₁ : Set (Sp R₁)) (hW₁ : IsOpen W₁) (hψW₁ : ∀ y, PsiUnitOn D₁.toPre y W₁)
    (hk₁ : (⟨RingHom.ker ψ₁, RingHom.ker_isPrime ψ₁⟩ : PrimeSpectrum R₁) ∈ W₁)
    {ξ₂ : Sp R₂ ⟶ S} {G₂ : Over (Sp R₂)} [GrpObj G₂] [IsCommMonObj G₂] {π₂ : G₂.left ⟶ G.left}
    {D₂ : DegData R₂ (maximalIdeal R₂)} {A₂ : PolAV (Sp (FractionRing R₂))} {U₂ : Unif (maximalIdeal R₂) D₂ A₂ G₂}
    (hU₂ : IsUnifOf F j e ξ₂ π₂ U₂) (W₂ : Set (Sp R₂)) (hW₂ : IsOpen W₂) (hψW₂ : ∀ y, PsiUnitOn D₂.toPre y W₂)
    (hk₂ : (⟨RingHom.ker ψ₂, RingHom.ker_isPrime ψ₂⟩ : PrimeSpectrum R₂) ∈ W₂)
    (hc : spMap ψ₁ ≫ ξ₁ = spMap ψ₂ ≫ ξ₂) (hr : Set.range (jK V ≫ spMap ψ₁ ≫ ξ₁) ⊆ Set.range j) :
    ∃ ε : D₁.toPre.X ≃+ D₂.toPre.X, ∀ y r₁ r₂, PsiCoord D₁.toPre y r₁ → PsiCoord D₂.toPre (ε y) r₂ →
      Associated (ψ₁ r₁ ^ 2) (ψ₂ r₂ ^ 2) := by sorry
