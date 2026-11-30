-- Prove2me | Theorems.hex_23.hex_f1.Thm_Octonion_right_alternative
-- name    : Octonion.right_alternative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:48.433526+00:00
-- url     : https://prove2.me/theorems/23f10638-a5d6-4550-8bfb-a04540c7e808
-- title:
--   Octonion: right alternative
-- statement:
--   The Octonion construction uses the right alternative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L156-L158
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L156-L158

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 1600000

theorem Octonion.right_alternative (a b : Octonion) :
    mul (mul b a) a = mul b (mul a a) := by sorry
