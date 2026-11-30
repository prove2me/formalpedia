-- Prove2me | Theorems.hex_1c.hex_90.Thm_CompositionAlgebra_mul_cstar_self
-- name    : CompositionAlgebra.mul_cstar_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:35:57.331343+00:00
-- url     : https://prove2.me/theorems/1c90bbfa-1be9-4fc4-a863-9f56041389f2
-- title:
--   Composition Algebra: mul cstar self
-- statement:
--   `x x* = N x • 1`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L275-L278
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L275-L278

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

theorem CompositionAlgebra.mul_cstar_self (x : C) : x * cstar x = (nf x) • (1 : C) := by sorry
