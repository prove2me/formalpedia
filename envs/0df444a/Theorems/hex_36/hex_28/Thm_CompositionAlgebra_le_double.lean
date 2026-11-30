-- Prove2me | Theorems.hex_36.hex_28.Thm_CompositionAlgebra_le_double
-- name    : CompositionAlgebra.le_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:11.414673+00:00
-- url     : https://prove2.me/theorems/36283168-b041-42fc-9253-1f69e5c2d10f
-- title:
--   Composition Algebra: le double
-- statement:
--   The Composition Algebra construction uses the le double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L156-L156
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L156-L156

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

theorem CompositionAlgebra.le_double (A : Submodule ℝ C) (u : C) : A ≤ double A u := by sorry
