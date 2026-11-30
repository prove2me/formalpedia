-- Prove2me | Theorems.hex_45.hex_af.Thm_GlobalTheory_T_exists_open_avoiding_non_generic
-- name    : GlobalTheory.T.exists_open_avoiding_non_generic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:39.748802+00:00
-- url     : https://prove2.me/theorems/45af3664-b0bb-4259-bbf4-1883a01f9fd2
-- title:
--   T: exists open avoiding non generic
-- statement:
--   The T construction uses the exists open avoiding non generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOpenAvoidingNonGenericStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOpenAvoidingNonGenericStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGeneric
import Mathlib
import Definitions.hex_64.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGenericStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_open_avoiding_non_generic : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (P : X → Prop) (G : Set X), IsOpen G → ∀ (U : X.Opens) (z : X), z ∈ U → (∀ q ∈ U, P q → ∀ η : X, η ⤳ q → η ≠ q → η ∈ G) → ∃ V : X.Opens, V ≤ U ∧ z ∈ V ∧ ∀ q ∈ V, P q → q ∈ G ∨ q ⤳ z := by sorry
