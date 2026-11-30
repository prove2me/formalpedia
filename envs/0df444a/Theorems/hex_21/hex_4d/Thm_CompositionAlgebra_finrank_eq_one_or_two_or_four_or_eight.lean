-- Prove2me | Theorems.hex_21.hex_4d.Thm_CompositionAlgebra_finrank_eq_one_or_two_or_four_or_eight
-- name    : CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:10.783274+00:00
-- url     : https://prove2.me/theorems/214d1ec3-b7a5-5474-a244-5c09c9adc8b6
-- title:
--   Composition Algebra: finrank eq one or two or four or eight
-- statement:
--   **Hurwitz's theorem (dimension form).** A finite-dimensional Euclidean composition algebra
--   has real dimension `1`, `2`, `4` or `8`.
--
--   `Composition/Instances.lean` exhibits `ℝ`, `ℂ`, `ℍ` and `𝕆` at the four values, so each is
--   attained. The *classification* — that those four are the only algebras, not just the only
--   dimensions — is `Composition/Classification.lean`'s `hurwitz_classification`, not this
--   theorem.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L341-L385
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L341-L385

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]

theorem CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight :
    Module.finrank ℝ C = 1 ∨ Module.finrank ℝ C = 2 ∨ Module.finrank ℝ C = 4 ∨
      Module.finrank ℝ C = 8 := by sorry
