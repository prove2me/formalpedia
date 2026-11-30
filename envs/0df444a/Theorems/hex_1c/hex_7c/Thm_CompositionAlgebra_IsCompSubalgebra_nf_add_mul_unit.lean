-- Prove2me | Theorems.hex_1c.hex_7c.Thm_CompositionAlgebra_IsCompSubalgebra_nf_add_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.nf_add_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:33.972484+00:00
-- url     : https://prove2.me/theorems/1c7c15dc-6acf-4ffa-96f1-7fc4b102c025
-- title:
--   Is Comp Subalgebra: nf add mul unit
-- statement:
--   The norm of an element of the doubled algebra splits: `N(p + q u) = N p + N q`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L200-L203
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L200-L203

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
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [Nontrivial C] [FiniteDimensional ℝ C]

theorem CompositionAlgebra.IsCompSubalgebra.nf_add_mul_unit {p : C} (hp : p ∈ A) {q : C} (hq : q ∈ A) :
    nf (p + q * u) = nf p + nf q := by sorry
