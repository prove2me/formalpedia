-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.valAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:08.83573+00:00
-- url     : https://prove2.me/submissions/22d594cd-f578-4123-a907-f676af2bce2d

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_e7.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_zero
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_valAt_iff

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
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LieModel
theorem _root_.solution (M : LieModel G ξ E) (h : genPt ξ ⤳ centre z) : M.ValAt z 0 1 :=
  (M.valAt_iff _ _ _).2 ⟨h, 1, M.extends_zero _, (comp_one _).symm⟩
end GlobalTheory.CompanionTheory.Ar.LieModel
