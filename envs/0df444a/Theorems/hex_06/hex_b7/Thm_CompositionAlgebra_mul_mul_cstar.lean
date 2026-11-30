-- Prove2me | Theorems.hex_06.hex_b7.Thm_CompositionAlgebra_mul_mul_cstar
-- name    : CompositionAlgebra.mul_mul_cstar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:56:27.526214+00:00
-- url     : https://prove2.me/theorems/06b7477f-621e-4bd7-80fe-a57fabb72c3a
-- title:
--   Composition Algebra: mul mul cstar
-- statement:
--   `(y x) x* = N x • y`. Immediate from right alternativity and `sq_eq`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L75-L80
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L75-L80

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
omit [Nontrivial C]

theorem CompositionAlgebra.mul_mul_cstar (x y : C) : (y * x) * cstar x = (nf x) • y := by sorry
