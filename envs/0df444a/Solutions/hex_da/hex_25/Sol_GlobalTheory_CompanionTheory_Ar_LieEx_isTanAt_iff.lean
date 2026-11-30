-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieEx.isTanAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:05:07.208444+00:00
-- url     : https://prove2.me/submissions/54d8d40e-bbfc-4363-9adf-2321de646339

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieEx
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {S : Scheme.{0}} {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S)
variable {M N P : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]
variable (G : Over S) [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieEx
theorem _root_.solution (v : epsAt x ⟶ G) : IsTanAt G x v ↔ (zsec x : _ ⟶ ob x R) ≫ v = 1 := by
  constructor
  · intro h
    exact Over.OverMorphism.ext h
  · intro h
    exact congrArg CommaMorphism.left h
end GlobalTheory.CompanionTheory.Ar.LieEx
