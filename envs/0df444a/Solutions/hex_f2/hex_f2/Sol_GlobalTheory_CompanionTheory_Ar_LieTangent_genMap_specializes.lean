-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.genMap_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:17:36.171427+00:00
-- url     : https://prove2.me/submissions/1c95aa4d-3bf7-451e-9e11-36959782e8c8

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieTangent
open LieInh
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution (p : Cpt ξ) {y : X} (hy : genPt ξ ⤳ y) (c : y ⤳ p.1) (s : X.presheaf.stalk p.1) :
    genMap ξ ⟨y, hy⟩ (X.presheaf.stalkSpecializes c s) = genMap ξ p s := by
  have e : X.presheaf.stalkSpecializes c ≫ X.presheaf.stalkSpecializes hy ≫ Scheme.stalkClosedPointTo ξ =
      X.presheaf.stalkSpecializes p.2 ≫ Scheme.stalkClosedPointTo ξ := by
    rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
  exact congrArg (fun g => g.hom s) e
end GlobalTheory.CompanionTheory.Ar.LieTangent
