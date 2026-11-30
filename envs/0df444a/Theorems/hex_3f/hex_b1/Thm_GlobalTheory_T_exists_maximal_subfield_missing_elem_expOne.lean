-- Prove2me | Theorems.hex_3f.hex_b1.Thm_GlobalTheory_T_exists_maximal_subfield_missing_elem_expOne
-- name    : GlobalTheory.T.exists_maximal_subfield_missing_elem_expOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:40:20.045584+00:00
-- url     : https://prove2.me/theorems/3fb12c47-2d4e-4b41-aaa0-d084ab456fb9
-- title:
--   T: exists maximal subfield missing elem exp One
-- statement:
--   The T construction uses the exists maximal subfield missing elem exp One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOneStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOneStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ed.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOne
import Definitions.hex_c2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_maximal_subfield_missing_elem_expOne : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (F : Subfield K), (∀ y : K, y ^ p ∈ F) → ∀ f : K, f ∉ F → ∃ L : Subfield K, F ≤ L ∧ f ∉ L ∧ IntermediateField.adjoin L ({f} : Set K) = ⊤ := by sorry
