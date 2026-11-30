-- Prove2me | solution 1 for GlobalTheory.T.affine_open_pullback_localization_spreads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:07:00.014177+00:00
-- url     : https://prove2.me/submissions/094a84d1-744c-495d-a673-39b84ed8b333

import Mathlib
import Definitions.hex_a9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreads
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreadsStatement
import Theorems.hex_d7.hex_dc.Thm_GlobalTheory_exists_affine_finitePresentation_of_affine_atPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R) [LocallyOfFinitePresentation π] [QuasiCompact π] [QuasiSeparated π] (C' : Type) [CommRing C'] [Algebra (Localization.AtPrime q.asIdeal) C'] (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens) (e' : Sp C' ≅ U'.toScheme), e'.hom ≫ U'.ι ≫ pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) = spMap (algebraMap (Localization.AtPrime q.asIdeal) C') → ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.FinitePresentation R B) (U₁ : T.Opens) (e₁ : Sp B ≅ U₁.toScheme), e₁.hom ≫ U₁.ι ≫ π = spMap (algebraMap R B) ∧ pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) ⁻¹ᵁ U₁ = U' ∧ Nonempty (((Localization.AtPrime q.asIdeal) ⊗[R] B) ≃ₐ[(Localization.AtPrime q.asIdeal)] C') := by
  first | exact @GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime | exact GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime | (intros; apply GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime <;> assumption)
end _root_.GlobalTheory.T
