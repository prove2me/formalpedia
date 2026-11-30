-- Prove2me | Theorems.hex_03.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_cMor_pt
-- name    : GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.cMor_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:30.975294+00:00
-- url     : https://prove2.me/theorems/0320c873-f74e-5d8c-acec-13e8e10e1cf1
-- title:
--   Univ: c Mor pt
-- statement:
--   The Univ construction uses the c Mor pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L314-L321

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
variable {L' : Type} [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L']
  [IsScalarTower R (TrivSqZeroExt R V) L'] {β : L →ₗ[R] L'}

theorem GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.cMor_pt (M : LieModel G x L) (M' : LieModel G (xB x V) L')
    (hj : ∀ y, (M'.pt (β y)).left =
      Spec.map (CommRingCat.ofHom (dualMap (algebraMap R (TrivSqZeroExt R V)))) ≫ (M.pt y).left)
    (q : V) (y : L) :
    cMor x V ≫ hom x (LinearMap.toSpanSingleton R V q) ≫ M.pt y =
      M'.pt ((TrivSqZeroExt.inr q : TrivSqZeroExt R V) • β y) := by sorry
