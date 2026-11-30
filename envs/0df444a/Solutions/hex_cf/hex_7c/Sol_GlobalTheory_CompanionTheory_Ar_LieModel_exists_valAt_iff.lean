-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.exists_valAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:00:14.509412+00:00
-- url     : https://prove2.me/submissions/9c05e8bf-c1b2-4a2f-ac4e-d9db7566bcfd

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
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
theorem _root_.solution (M : LieModel G ξ E) (z : Spec (CommRingCat.of R) ⟶ X) (e : E) :
    (∃ w, M.ValAt z e w) ↔ ∃ h : genPt ξ ⤳ centre z, e ∈ M.lat ⟨centre z, h⟩ := by
  constructor
  · rintro ⟨_, h, v, hv, -⟩
    exact ⟨h, (M.mem_lat_iff _ _).2 ⟨v, hv⟩⟩
  · rintro ⟨h, he⟩
    obtain ⟨v, hv⟩ := (M.mem_lat_iff _ _).1 he
    exact ⟨_, (M.valAt_iff _ _ _).2 ⟨h, v, hv, rfl⟩⟩
end GlobalTheory.CompanionTheory.Ar.LieModel
