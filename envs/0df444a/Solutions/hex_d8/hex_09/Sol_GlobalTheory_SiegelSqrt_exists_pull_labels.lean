-- Prove2me | solution 1 for GlobalTheory.SiegelSqrt.exists_pull_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:14:20.634735+00:00
-- url     : https://prove2.me/submissions/02569cd0-3217-4307-8283-d65ff77d6e04

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_9a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZeroStatement
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsionStatement
import Definitions.hex_76.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundleStatement
import Definitions.hex_f1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundleStatement
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LamIsoOfDoublingPullbackEqDiagonalSqStatement
import Definitions.hex_64.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPrincipalPolarizationSymmetricSquareRootStatement
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtale
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_cd.hex_c5.Thm_GlobalTheory_SiegelPull_push_secPull
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_SiegelPull_secPull_left
import Theorems.hex_37.hex_5f.Thm_P2M_GlobalTheory_SiegelPull_push_secPull__2fba64864566
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegelSqrt
open GlobalTheory.SiegelPullComp GlobalTheory.SiegelRingChange
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {f : S' ⟶ S} {φ : A'.left ⟶ A.left}
namespace GlobalTheory.SiegelSqrt
theorem _root_.solution (h : IsGrpPullback A' A f φ) {C : Type} [Group C] (n : ℕ)
    (i : C →* (𝟙_ (Over S) ⟶ A)) (hi : Labels A n i) :
    ∃ i' : C →* (𝟙_ (Over S') ⟶ A'), (∀ c, (i' c).left ≫ φ = f ≫ (i c).left) ∧ Labels A' n i' := by
  have hmul : ∀ x y : 𝟙_ (Over S) ⟶ A, GlobalTheory.SiegelPull.secPull h (x * y) =
      GlobalTheory.SiegelPull.secPull h x * GlobalTheory.SiegelPull.secPull h y := by
    intro x y
    apply GlobalTheory.SiegelPull.push_injective h (𝟙_ (Over S'))
    rw [map_mul, GlobalTheory.SiegelPull.push_secPull', GlobalTheory.SiegelPull.push_secPull', GlobalTheory.SiegelPull.push_secPull',
      MonObj.comp_mul]
  refine ⟨MonoidHom.mk' (fun c => GlobalTheory.SiegelPull.secPull h (i c)) (fun a b => by rw [map_mul]; exact hmul _ _),
    fun c => GlobalTheory.SiegelPull.secPull_left h (i c), ?_⟩
  intro k _ _ t
  have hp := hi k (t ≫ f)
  have hinj := GlobalTheory.SiegelPull.push_injective h (Over.mk t)
  have key : ∀ c, pushHom h (Over.mk t) (toUnit (Over.mk t) ≫ GlobalTheory.SiegelPull.secPull h (i c)) =
      toUnit (Over.mk (t ≫ f)) ≫ i c := fun c => GlobalTheory.SiegelPull.push_secPull h (i c) (Over.mk t)
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun c hc => hp.2 c ?_⟩
  · have hpx : pushHom h (Over.mk t) x ^ n = 1 := by rw [← map_pow, hx, map_one]
    obtain ⟨c, hc⟩ := (hp.1 (pushHom h (Over.mk t) x)).1 hpx
    exact ⟨c, hinj ((key c).symm ▸ hc)⟩
  · rintro ⟨c, rfl⟩
    apply hinj
    rw [map_pow, map_one]
    exact (hp.1 _).2 ⟨c, key c⟩
  · rw [← key c]
    have hc' : toUnit (Over.mk t) ≫ GlobalTheory.SiegelPull.secPull h (i c) = 1 := hc
    rw [hc', map_one]
end GlobalTheory.SiegelSqrt
