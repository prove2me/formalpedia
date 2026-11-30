-- Prove2me | Theorems.hex_0e.hex_79.Thm_GlobalTheory_T_exists_root_of_unit_zero_dimensional
-- name    : GlobalTheory.T.exists_root_of_unit_zero_dimensional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:45.96758+00:00
-- url     : https://prove2.me/theorems/0e7963be-cdef-47b3-8d42-25ca4dd49131
-- title:
--   T: exists root of unit zero dimensional
-- statement:
--   The T construction uses the exists root of unit zero dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootOfUnitZeroDimensionalStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootOfUnitZeroDimensionalStatement.lean#L5-L6

import Mathlib
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensional
import Mathlib
import Definitions.hex_2a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_root_of_unit_zero_dimensional : ∀ (R : Type) [CommRing R] [Ring.KrullDimLE 0 R] (q : ℕ), 0 < q → IsUnit (q : R) → ∀ u : Rˣ, (∀ m : Ideal R, m.IsMaximal → ∃ x : R, x ^ q - (u : R) ∈ m) → ∃ v : Rˣ, v ^ q = u := by sorry
