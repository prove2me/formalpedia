-- Prove2me | Theorems.hex_1f.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_mul
-- name    : CompositionAlgebra.IsCompSubalgebra.unit_mul_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:35.187843+00:00
-- url     : https://prove2.me/theorems/1f9d61ac-2691-4dd2-a065-c0827399d676
-- title:
--   Is Comp Subalgebra: unit mul mul
-- statement:
--   **Second Cayley–Dickson rule**: `(a u) b = (a b*) u`. Note `a` is arbitrary: only
--   `b ∈ A` is used.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L178-L184
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L178-L184

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu

theorem CompositionAlgebra.IsCompSubalgebra.unit_mul_mul (a : C) {b : C} (hb : b ∈ A) :
    (a * u) * b = (a * cstar b) * u := by sorry
