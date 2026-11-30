-- Prove2me | Theorems.hex_1c.hex_82.Thm_CompositionAlgebra_cstar_mul_self
-- name    : CompositionAlgebra.cstar_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:36:33.682843+00:00
-- url     : https://prove2.me/theorems/1c824ce1-ea6a-53e0-aad6-da99758638c0
-- title:
--   Composition Algebra: cstar mul self
-- statement:
--   `x* x = N x • 1`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L281-L284
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L281-L284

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

theorem CompositionAlgebra.cstar_mul_self (x : C) : cstar x * x = (nf x) • (1 : C) := by sorry
