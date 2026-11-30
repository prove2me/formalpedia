-- Prove2me | Theorems.hex_47.hex_77.Thm_GlobalTheory_T_pseudoCharacter_eq_zero_of_isNilpotent
-- name    : GlobalTheory.T.pseudoCharacter_eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:38.417062+00:00
-- url     : https://prove2.me/theorems/4777c199-6dec-5f68-a5e4-67bbba8d2330
-- title:
--   T: pseudo Character eq zero of is Nilpotent
-- statement:
--   The T construction uses the pseudo Character eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotent
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_51.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotentStatement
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

theorem GlobalTheory.T.pseudoCharacter_eq_zero_of_isNilpotent : ∀ (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R] (d : ℕ) (T : R →ₗ[k] k), IsPsChar d (fun x => T x) → ∀ x : R, IsNilpotent x → T x = 0 := by sorry
