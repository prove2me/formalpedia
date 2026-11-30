-- Prove2me | Theorems.hex_08.hex_05.Thm_GlobalTheory_T_exists_open_iso_of_bijective_geom
-- name    : GlobalTheory.T.exists_open_iso_of_bijective_geom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:21:16.05651+00:00
-- url     : https://prove2.me/theorems/0805e58c-2c18-4bf2-85da-6fd62ef6f856
-- title:
--   T: exists open iso of bijective geom
-- statement:
--   The T construction uses the exists open iso of bijective geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
import Mathlib
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_open_iso_of_bijective_geom : ∀ (K : Type) [Field K] [CharZero K] (X T : Scheme.{0}) [IsIntegral X] [IsIntegral T] (f : X ⟶ T) (q : T ⟶ Spec (.of K)), LocallyOfFiniteType f → LocallyQuasiFinite f → IsSeparated f → QuasiCompact f → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T), ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → ∃ U : T.Opens, Nonempty U ∧ IsIso (f ∣_ U) := by sorry
