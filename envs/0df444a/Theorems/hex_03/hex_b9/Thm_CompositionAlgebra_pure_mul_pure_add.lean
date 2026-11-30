-- Prove2me | Theorems.hex_03.hex_b9.Thm_CompositionAlgebra_pure_mul_pure_add
-- name    : CompositionAlgebra.pure_mul_pure_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:33:31.269087+00:00
-- url     : https://prove2.me/theorems/03b9ca3e-b66d-536d-9415-7405c6841743
-- title:
--   Composition Algebra: pure mul pure add
-- statement:
--   Two pure elements anticommute up to their inner product:
--   `x y + y x = -2⟪x, y⟫ • 1`. This is the Clifford relation.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L345-L348
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L345-L348

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.pure_mul_pure_add {x y : C} (hx : IsPure x) (hy : IsPure y) :
    x * y + y * x = -(2 * ip x y) • (1 : C) := by sorry
