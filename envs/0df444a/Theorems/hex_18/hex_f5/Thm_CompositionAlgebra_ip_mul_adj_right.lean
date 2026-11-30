-- Prove2me | Theorems.hex_18.hex_f5.Thm_CompositionAlgebra_ip_mul_adj_right
-- name    : CompositionAlgebra.ip_mul_adj_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:07:47.53262+00:00
-- url     : https://prove2.me/theorems/18f5cd0c-020c-46d0-a4dd-f1f5058018a9
-- title:
--   Composition Algebra: ip mul adj right
-- statement:
--   `⟪x y, z⟫ = ⟪x, z y*⟫`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L238-L244
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L238-L244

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

theorem CompositionAlgebra.ip_mul_adj_right (x y z : C) : ip (x * y) z = ip x (z * cstar y) := by sorry
