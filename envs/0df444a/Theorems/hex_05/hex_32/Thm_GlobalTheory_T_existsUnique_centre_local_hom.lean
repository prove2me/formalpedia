-- Prove2me | Theorems.hex_05.hex_32.Thm_GlobalTheory_T_existsUnique_centre_local_hom
-- name    : GlobalTheory.T.existsUnique_centre_local_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:12.611342+00:00
-- url     : https://prove2.me/theorems/05328ddd-db94-5d62-b7db-d501a890cc68
-- title:
--   T: exists Unique centre local hom
-- statement:
--   The T construction uses the exists Unique centre local hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueCentreLocalHomStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueCentreLocalHomStatement.lean#L7-L8

import Mathlib
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHom
import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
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

theorem GlobalTheory.T.existsUnique_centre_local_hom : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X), IsCptGen ξ → ∀ (p : Cpt ξ) (R : Type) [CommRing R] [IsLocalRing R] (φ : regAt ξ p →+* R), IsLocalHom φ → ∃! z : Spec (CommRingCat.of R) ⟶ X, centre z = p.1 ∧ ∀ a : regAt ξ p, ValAt ξ z (a : Ω) (φ a) := by sorry
