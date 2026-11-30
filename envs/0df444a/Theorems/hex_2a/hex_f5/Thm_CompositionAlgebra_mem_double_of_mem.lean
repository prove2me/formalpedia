-- Prove2me | Theorems.hex_2a.hex_f5.Thm_CompositionAlgebra_mem_double_of_mem
-- name    : CompositionAlgebra.mem_double_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:01.376053+00:00
-- url     : https://prove2.me/theorems/2af53ec3-a534-49a8-bafd-9f5a9763a71b
-- title:
--   Composition Algebra: mem double of mem
-- statement:
--   The Composition Algebra construction uses the mem double of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L159-L160
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L159-L160

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
omit [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C] [FiniteDimensional ℝ C]

theorem CompositionAlgebra.mem_double_of_mem {A : Submodule ℝ C} {u x : C} (hx : x ∈ A) : x ∈ double A u := by sorry
