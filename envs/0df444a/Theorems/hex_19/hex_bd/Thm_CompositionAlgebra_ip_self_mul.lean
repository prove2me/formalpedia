-- Prove2me | Theorems.hex_19.hex_bd.Thm_CompositionAlgebra_ip_self_mul
-- name    : CompositionAlgebra.ip_self_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:53.397346+00:00
-- url     : https://prove2.me/theorems/19bdb081-3fac-49f5-ab56-70960473a5c0
-- title:
--   Composition Algebra: ip self mul
-- statement:
--   `⟪x, z x⟫ = ⟪1, z⟫ N x`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L247-L251
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L247-L251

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

theorem CompositionAlgebra.ip_self_mul (x z : C) : ip x (z * x) = ip 1 z * nf x := by sorry
