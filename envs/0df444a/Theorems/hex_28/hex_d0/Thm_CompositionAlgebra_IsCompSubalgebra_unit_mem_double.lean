-- Prove2me | Theorems.hex_28.hex_d0.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mem_double
-- name    : CompositionAlgebra.IsCompSubalgebra.unit_mem_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:59.987053+00:00
-- url     : https://prove2.me/theorems/28d0b04d-d621-4463-aab6-ea9fa4a7bc20
-- title:
--   Is Comp Subalgebra: unit mem double
-- statement:
--   The Is Comp Subalgebra construction uses the unit mem double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L170-L172
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L170-L172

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
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
omit [Nontrivial C] [FiniteDimensional ℝ C]

theorem CompositionAlgebra.IsCompSubalgebra.unit_mem_double : u ∈ double A u := by sorry
