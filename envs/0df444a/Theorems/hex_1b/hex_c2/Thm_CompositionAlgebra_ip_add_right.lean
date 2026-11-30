-- Prove2me | Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
-- name    : CompositionAlgebra.ip_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:15.596748+00:00
-- url     : https://prove2.me/theorems/1bc2fb60-14f1-534b-ae73-cb21c083ab72
-- title:
--   Composition Algebra: ip add right
-- statement:
--   The Composition Algebra construction uses the ip add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L92-L92
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L92-L92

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

theorem CompositionAlgebra.ip_add_right (x y z : C) : ip x (y + z) = ip x y + ip x z := by sorry
