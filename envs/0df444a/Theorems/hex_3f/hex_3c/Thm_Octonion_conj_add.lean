-- Prove2me | Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
-- name    : Octonion.conj_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:13:05.904525+00:00
-- url     : https://prove2.me/theorems/3f3c3a38-1a76-451c-8760-16f653e673ad
-- title:
--   Octonion: conj add
-- statement:
--   Conjugation is additive.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L70-L71
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L70-L71

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.conj_add (x y : Octonion) : conj (x + y) = conj x + conj y := by sorry
