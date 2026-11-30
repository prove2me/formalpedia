-- Prove2me | Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
-- name    : CompositionAlgebra.ip_sub_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:18.892971+00:00
-- url     : https://prove2.me/theorems/0d14edd4-516f-5c1e-8d62-e40a8a77ec36
-- title:
--   Composition Algebra: ip sub left
-- statement:
--   The Composition Algebra construction uses the ip sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L93-L93
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L93-L93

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

theorem CompositionAlgebra.ip_sub_left (x y z : C) : ip (x - y) z = ip x z - ip y z := by sorry
