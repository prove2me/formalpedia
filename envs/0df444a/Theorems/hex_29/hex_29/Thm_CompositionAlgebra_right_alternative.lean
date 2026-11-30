-- Prove2me | Theorems.hex_29.hex_29.Thm_CompositionAlgebra_right_alternative
-- name    : CompositionAlgebra.right_alternative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:41.743093+00:00
-- url     : https://prove2.me/theorems/2929b47a-3bc7-4a21-ad47-a98c1d6b9da9
-- title:
--   Composition Algebra: right alternative
-- statement:
--   **Right alternativity**: `(y x) x = y (x x)`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L319-L326
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L319-L326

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

theorem CompositionAlgebra.right_alternative (x y : C) : (y * x) * x = y * (x * x) := by sorry
