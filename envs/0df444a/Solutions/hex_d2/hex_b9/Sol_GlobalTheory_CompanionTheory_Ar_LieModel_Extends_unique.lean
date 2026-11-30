-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.Extends.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:41.578494+00:00
-- url     : https://prove2.me/submissions/11a2b2d4-66d4-43cb-bb0b-b49981ebfdcc

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_4e.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_tan_ext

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
open GlobalTheory.CompanionTheory.Ar.LieModel
variable (M : LieModel G ξ E)
variable {M}
namespace GlobalTheory.CompanionTheory.Ar.LieModel
namespace Extends
theorem _root_.solution {p : Cpt ξ} (hp : Function.Injective (genMap ξ p)) {e : E}
    {v v' : epsAt (R := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) ⟶ G}
    (h : M.Extends p e v) (h' : M.Extends p e v') : v = v' :=
  tan_ext hp h.1 h'.1 (h.2.symm.trans h'.2)
end Extends
end GlobalTheory.CompanionTheory.Ar.LieModel
