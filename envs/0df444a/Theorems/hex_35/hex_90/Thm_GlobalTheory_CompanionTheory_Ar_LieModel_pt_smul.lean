-- Prove2me | Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
-- name    : GlobalTheory.CompanionTheory.Ar.LieModel.pt_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:19:07.062505+00:00
-- url     : https://prove2.me/theorems/359007e4-e9ed-4f57-b000-7109a45c6d60
-- title:
--   Lie Model: pt smul
-- statement:
--   The Lie Model construction uses the pt smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L210-L212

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
open GlobalTheory.CompanionTheory.Ar.LieModel

theorem GlobalTheory.CompanionTheory.Ar.LieModel.pt_smul {R : Type} [CommRing R] {x : Spec (CommRingCat.of R) ⟶ X} {E : Type} [AddCommGroup E] [Module R E]
    (M : LieModel G x E) (c : R) (e : E) : M.pt (c • e) = epsScale x c ≫ M.pt e := by sorry
