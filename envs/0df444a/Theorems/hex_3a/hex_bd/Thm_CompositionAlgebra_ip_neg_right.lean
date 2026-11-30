-- Prove2me | Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
-- name    : CompositionAlgebra.ip_neg_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:33:24.639279+00:00
-- url     : https://prove2.me/theorems/3abda2df-941d-4b32-9d0e-1537551d52bf
-- title:
--   Composition Algebra: ip neg right
-- statement:
--   The Composition Algebra construction uses the ip neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L100-L100
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L100-L100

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

theorem CompositionAlgebra.ip_neg_right (x y : C) : ip x (-y) = -ip x y := by sorry
