-- Prove2me | Theorems.hex_11.hex_a9.Thm_GlobalTheory_T_harishChandraInductionGL_isCharacter
-- name    : GlobalTheory.T.harishChandraInductionGL_isCharacter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:25:24.016228+00:00
-- url     : https://prove2.me/theorems/11a942e0-4814-56e6-94a9-84f10215ba27
-- title:
--   T: harish Chandra Induction GL is Character
-- statement:
--   The T construction uses the harish Chandra Induction GL is Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLIsCharacterStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLIsCharacterStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacter
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harishChandraInductionGL_isCharacter : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ), IsChar ℂ ℂ α → IsChar ℂ ℂ β → IsChar ℂ ℂ (hc a b α β n) := by sorry
