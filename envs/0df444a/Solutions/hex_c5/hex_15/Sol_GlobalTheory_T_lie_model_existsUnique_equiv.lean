-- Prove2me | solution 1 for GlobalTheory.T.lie_model_existsUnique_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:56.910439+00:00
-- url     : https://prove2.me/submissions/38a3f4ab-339a-48d3-971d-6092d59acaaa

import Mathlib
import Definitions.hex_69.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquiv
import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Theorems.hex_09.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_existsUnique_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (R : Type) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S) (E E' : Type) [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E'] (M : LieModel G x E) (M' : LieModel G x E'), ∃! f : E ≃ₗ[R] E', ∀ e, M'.pt (f e) = M.pt e := by
  first | exact @GlobalTheory.CompanionTheory.Ar.lieModel_existsUnique_equiv | exact GlobalTheory.CompanionTheory.Ar.lieModel_existsUnique_equiv | (intros; apply GlobalTheory.CompanionTheory.Ar.lieModel_existsUnique_equiv <;> assumption)
end _root_.GlobalTheory.T
