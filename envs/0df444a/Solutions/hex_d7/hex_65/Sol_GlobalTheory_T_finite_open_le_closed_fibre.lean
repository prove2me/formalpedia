-- Prove2me | solution 1 for GlobalTheory.T.finite_open_le_closed_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:47.090764+00:00
-- url     : https://prove2.me/submissions/7e6c076f-b45c-4270-8494-10adb058b102

import Mathlib
import Definitions.hex_45.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenLeClosedFibre
import Mathlib
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenLeClosedFibreStatement
import Theorems.hex_95.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_BT_isFinite_open_le_of_closedFibre_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) (U U' : X.Opens), IsFinite (U.ι ≫ f) → (∀ x : X, f x = IsLocalRing.closedPoint R → x ∈ U') → U ≤ U' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.isFinite_open_le_of_closedFibre_le | exact GlobalTheory.CompanionTheory.Ar.BT.isFinite_open_le_of_closedFibre_le | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.isFinite_open_le_of_closedFibre_le <;> assumption)
end _root_.GlobalTheory.T
