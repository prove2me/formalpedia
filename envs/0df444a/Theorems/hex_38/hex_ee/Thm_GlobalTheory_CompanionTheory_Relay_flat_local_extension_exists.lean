-- Prove2me | Theorems.hex_38.hex_ee.Thm_GlobalTheory_CompanionTheory_Relay_flat_local_extension_exists
-- name    : GlobalTheory.CompanionTheory.Relay.flat_local_extension_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:57.865265+00:00
-- url     : https://prove2.me/theorems/38ee06dc-f061-49a3-9c73-4372cc3a5784
-- title:
--   Relay: flat local extension exists
-- statement:
--   The Relay construction uses the flat local extension exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLocalExtensionExists.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLocalExtensionExists.lean#L5-L6

import Mathlib
import Definitions.hex_f3.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MiOpen
import Definitions.hex_7b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLocalExtensionExists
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

theorem GlobalTheory.CompanionTheory.Relay.flat_local_extension_exists : ∀ (R : Type) [CommRing R] (X Y : Scheme.{0}) (j : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation j], (∀ (P : Ideal R) [P.IsPrime], ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Algebra R R') (X' Y' : Scheme.{0}) (j' : X' ⟶ Y') (q' : Y' ⟶ Spec (CommRingCat.of R')) (a : X' ⟶ X) (b : Y' ⟶ Y) (U : X'.Opens), Module.Flat R R' ∧ (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P ∧ IsPullback b q' q (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ∧ IsPullback a j' j b ∧ IsOpenImmersion (U.ι ≫ j') ∧ ∀ x : X', q' (j' x) = IsLocalRing.closedPoint R' → x ∈ U) → IsOpenImmersion j := by sorry
