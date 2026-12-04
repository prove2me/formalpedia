-- Prove2me | Theorems.hex_29.hex_95.Thm_GlobalTheory_Ex_OneGen_basis_at_trait
-- name    : GlobalTheory.Ex.OneGen.basis_at_trait
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:30:31.48155+00:00
-- url     : https://prove2.me/theorems/2995befd-1d0b-5f43-ad86-8b8b866e209e
-- title:
--   One Gen: basis at trait
-- statement:
--   The One Gen construction uses the basis at trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L145-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L145-L206

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibreStatement
import Definitions.hex_4a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAtStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocusStatement
import Definitions.hex_20.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeneratingSectionFiniteExtNormalDomainIsBasisStatement
import Definitions.hex_42.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalAdjoinAlgebraicStatement
import Definitions.hex_37.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtensionStatement
import Definitions.hex_78.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtensStatement
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTraitStatement
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen
set_option maxHeartbeats 800000

theorem GlobalTheory.Ex.OneGen.basis_at_trait (hV : HV) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}}
    (t : SAB H S) {K₂ K : Type} [Field K₂] [Field K] (e : K₂ →+* K) {x₂ : Sp K₂ ⟶ S} {x₀ : Sp K ⟶ S}
    (he : spMap e ≫ x₂ = x₀) {θ : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x₂))} (hθ : UnivBasis t.G t.PP.L x₂ θ)
    (hext : ∀ (F : Type) [Field F] [IsAlgClosed F] (g : K₂ →+* F), ∃ g' : K →+* F, g'.comp e = g)
    {th : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x₀))} (eth : pl e he (SecM.ofSec t.G θ) = SecM.ofSec t.G th)
    {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) {I : Type} (y : I → K)
    (hy : ∀ (F : Type) [Field F] [IsAlgClosed F] (g : K →+* F) (x' : Sp F ⟶ S) (h : spMap g ≫ x₀ = x') (a : F)
      (th' : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x'))),
      SecM.ofSec t.G th' = @id Γ((Over.mk x').left, ⊤) (fnOf a) •
        SecM.ofSec t.G (VVRank.pullS t.G _ (Over.homMk (spMap g) h : Over.mk x' ⟶ Over.mk x₀) th) →
      (∀ i, ∃ z, ThG t.G t.PP.L t.PP.rig m th' z (fnOf (a * g (y i)))) ∧
        ∀ z (c : F), ThG t.G t.PP.L t.PP.rig m th' z (fnOf c) → ∃ i, c = a * g (y i))
    {R : Type} (a₂ : R → K₂) (hint : ∀ A : ValuationSubring K, (∀ r, e (a₂ r) ∈ A) → (∀ i, y i ∈ A) ∧ ∃ i, A.valuation (y i) = 1)
    {W W' : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [CommRing W'] [IsDomain W'] [IsLocalRing W']
    (hW : GlobalTheory.LN.CDvr W) (hW' : GlobalTheory.LN.CDvr W') (io : W →+* W') (hi : Function.Injective io) (hf : io.Finite)
    (hu : IsUnit (m : W)) (gam : K₂ →+* FractionRing W) (hg : ∀ r, ∃ w, gam (a₂ r) = algebraMap W _ w) (χ : Sp W ⟶ S)
    (hχ : spMap gam ≫ x₂ = jK W ≫ χ) {t₁ : SAB H (Sp W)} (m₁ : SABMap t₁ t χ) (hp : GlobalTheory.LN.PolAt t₁ (jK W))
    {t' : SAB H (Sp W')} (m' : SABMap t' t (spMap io ≫ χ)) (P : PELUnif (maximalIdeal W') t') :
    ∃ b : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk χ)),
      GlobalTheory.LN.BasisAlong t.G t.PP.L 1 (𝟙 (Over.mk χ)) (fun _ : Fin 1 => b) ∧
      pl (algebraMap W (FractionRing W)) (x' := jK W ≫ χ) rfl (SecM.ofSec t.G b) = pl gam hχ (SecM.ofSec t.G θ) := by sorry
