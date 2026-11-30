-- Prove2me | Theorems.hex_19.hex_c8.Thm_Quaternion_finrank_comp
-- name    : Quaternion.finrank_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:20:38.783922+00:00
-- url     : https://prove2.me/theorems/19c8864f-b536-460d-8b73-a317bd189979
-- title:
--   Quaternion: finrank comp
-- statement:
--   The Quaternion construction uses the finrank comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Instances.lean#L219-L219
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Instances.lean#L219-L219

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open CompositionAlgebra
open scoped Quaternion

theorem Quaternion.finrank_comp : Module.finrank ℝ ℍ[ℝ] = 4 := by sorry
