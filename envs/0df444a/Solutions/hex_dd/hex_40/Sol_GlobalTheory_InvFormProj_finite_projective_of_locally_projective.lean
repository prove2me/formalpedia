-- Prove2me | solution 1 for GlobalTheory.InvFormProj.finite_projective_of_locally_projective
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:08:03.119899+00:00
-- url     : https://prove2.me/submissions/5d4a6269-6055-4ec6-8d14-93b57ea6d1e0

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedHomAlgebraMap
import Definitions.hex_f5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystallineFormLiftDifferenceEqSum
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantOneFormsAbelianSchemeFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvFormProj

theorem solution (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ q : PrimeSpectrum R, ∃ r : R, r ∉ q.asIdeal ∧ ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F)
      (_ : Module (Localization.Away r) F) (_ : IsScalarTower R (Localization.Away r) F)
      (_ : Module.Finite (Localization.Away r) F) (_ : Module.Projective (Localization.Away r) F)
      (ϕ : M →ₗ[R] F), IsBaseChange (Localization.Away r) ϕ) :
    Module.Finite R M ∧ Module.Projective R M := by
  choose r hr F iAG iMR iMA iST iFin iProj ϕ hϕ using h
  have key : ∀ q : PrimeSpectrum R,
      Module.FinitePresentation (Localization.Away (r q)) (LocalizedModule.Away (r q) M) ∧
        Module.Flat R (LocalizedModule.Away (r q) M) := by
    intro q
    letI := iAG q
    letI := iMR q
    letI := iMA q
    haveI := iST q
    haveI := iFin q
    haveI := iProj q
    let e : LocalizedModule.Away (r q) M ≃ₗ[Localization.Away (r q)] F q :=
      (IsLocalizedModule.isBaseChange (Submonoid.powers (r q)) (Localization.Away (r q))
        (LocalizedModule.mkLinearMap (Submonoid.powers (r q)) M)).equiv.symm.trans (hϕ q).equiv
    haveI : Module.Finite (Localization.Away (r q)) (LocalizedModule.Away (r q) M) :=
      Module.Finite.equiv e.symm
    haveI : Module.Projective (Localization.Away (r q)) (LocalizedModule.Away (r q) M) :=
      Module.Projective.of_equiv e.symm
    exact ⟨Module.finitePresentation_of_projective _ _,
      Module.Flat.trans R (Localization.Away (r q)) (LocalizedModule.Away (r q) M)⟩
  have hs : Ideal.span (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hr ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  haveI hFP : Module.FinitePresentation R M := by
    refine Module.FinitePresentation.of_localizationSpan (Set.range r) hs ?_
    rintro ⟨_, q, rfl⟩
    exact (key q).1
  haveI hFl : Module.Flat R M := by
    refine Module.flat_of_localized_span R M (Set.range r) hs ?_
    rintro ⟨_, q, rfl⟩
    exact (key q).2
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
