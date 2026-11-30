-- Prove2me | Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
-- name    : CompositionAlgebra.ip_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:36.562638+00:00
-- url     : https://prove2.me/theorems/48549c4d-3e39-5a66-a46e-3ec8b4c0b4fe
-- title:
--   Composition Algebra: ip smul left
-- statement:
--   The Composition Algebra construction uses the ip smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L95-L95
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L95-L95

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

theorem CompositionAlgebra.ip_smul_left (r : ℝ) (x y : C) : ip (r • x) y = r * ip x y := by sorry
