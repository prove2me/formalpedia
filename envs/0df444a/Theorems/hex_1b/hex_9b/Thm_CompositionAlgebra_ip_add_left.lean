-- Prove2me | Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
-- name    : CompositionAlgebra.ip_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:35.193018+00:00
-- url     : https://prove2.me/theorems/1b9ba554-fa47-40e8-9542-87a5fd06ec40
-- title:
--   Composition Algebra: ip add left
-- statement:
--   The Composition Algebra construction uses the ip add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L91-L91
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L91-L91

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

theorem CompositionAlgebra.ip_add_left (x y z : C) : ip (x + y) z = ip x z + ip y z := by sorry
