-- Prove2me | Theorems.hex_1d.hex_bc.Thm_GlobalTheory_T_pseudoCharacter_apply_idempotent_nat_le
-- name    : GlobalTheory.T.pseudoCharacter_apply_idempotent_nat_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:52.731357+00:00
-- url     : https://prove2.me/theorems/1dbc9a15-532b-4008-aad4-ccadd960938f
-- title:
--   T: pseudo Character apply idempotent nat le
-- statement:
--   The T construction uses the pseudo Character apply idempotent nat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterApplyIdempotentNatLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterApplyIdempotentNatLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterApplyIdempotentNatLe
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterApplyIdempotentNatLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pseudoCharacter_apply_idempotent_nat_le : ∀ (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R] (d : ℕ) (T : R →ₗ[k] k), IsPsChar d (fun x => T x) → ∀ e : R, IsIdempotentElem e → (∃ m : ℕ, m ≤ d ∧ T e = m) ∧ (T e = 0 → ∀ y : R, T (e * y) = 0) := by sorry
