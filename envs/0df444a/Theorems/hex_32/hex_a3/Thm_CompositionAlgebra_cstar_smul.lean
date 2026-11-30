-- Prove2me | Theorems.hex_32.hex_a3.Thm_CompositionAlgebra_cstar_smul
-- name    : CompositionAlgebra.cstar_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:44.507232+00:00
-- url     : https://prove2.me/theorems/32a3e2f0-00d7-429c-8e00-aa301b882ec4
-- title:
--   Composition Algebra: cstar smul
-- statement:
--   The Composition Algebra construction uses the cstar smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L182-L184
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L182-L184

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

theorem CompositionAlgebra.cstar_smul (r : ℝ) (x : C) : cstar (r • x) = r • cstar x := by sorry
