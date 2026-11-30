-- Prove2me | Theorems.hex_23.hex_f8.Thm_CompositionAlgebra_cstar_neg
-- name    : CompositionAlgebra.cstar_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:52.685388+00:00
-- url     : https://prove2.me/theorems/23f8653c-1c29-4020-b500-64c243938ea3
-- title:
--   Composition Algebra: cstar neg
-- statement:
--   The Composition Algebra construction uses the cstar neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L190-L192
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L190-L192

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

theorem CompositionAlgebra.cstar_neg (x : C) : cstar (-x) = -cstar x := by sorry
