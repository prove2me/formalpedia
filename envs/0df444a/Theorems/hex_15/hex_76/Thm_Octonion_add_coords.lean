-- Prove2me | Theorems.hex_15.hex_76.Thm_Octonion_add_coords
-- name    : Octonion.add_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:16:13.942041+00:00
-- url     : https://prove2.me/theorems/1576542d-673a-43ab-a5f4-50910956f107
-- title:
--   Octonion: add coords
-- statement:
--   The Octonion construction uses the add coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L75-L75
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L75-L75

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.add_coords (a b : Octonion) (i : Fin 8) : (a + b).coords i = a.coords i + b.coords i := by sorry

attribute [defeq] Octonion.add_coords
