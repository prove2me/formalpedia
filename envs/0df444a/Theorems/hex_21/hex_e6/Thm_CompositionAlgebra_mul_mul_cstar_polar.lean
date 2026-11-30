-- Prove2me | Theorems.hex_21.hex_e6.Thm_CompositionAlgebra_mul_mul_cstar_polar
-- name    : CompositionAlgebra.mul_mul_cstar_polar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:33:26.217163+00:00
-- url     : https://prove2.me/theorems/21e65255-ec19-599e-bbb5-b87f833becce
-- title:
--   Composition Algebra: mul mul cstar polar
-- statement:
--   Polarisation of `mul_mul_cstar`: `(y x) w* + (y w) x* = 2⟪x,w⟫ • y`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L95-L102
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L95-L102

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
omit [Nontrivial C]

theorem CompositionAlgebra.mul_mul_cstar_polar (x w y : C) :
    (y * x) * cstar w + (y * w) * cstar x = (2 * ip x w) • y := by sorry
