-- Prove2me | Theorems.hex_36.hex_49.Thm_CompositionAlgebra_hurwitz_classification
-- name    : CompositionAlgebra.hurwitz_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:25:10.653396+00:00
-- url     : https://prove2.me/theorems/3649f190-278f-41e7-8bab-5048a657696b
-- title:
--   Composition Algebra: hurwitz classification
-- statement:
--   **Hurwitz's theorem (classification form).** A finite-dimensional Euclidean composition
--   algebra is isomorphic, as a composition algebra, to `ℝ`, `ℂ`, `ℍ` or `𝕆`.
--
--   The isomorphism preserves the unit, the product and the norm form (`IsCompIso`).
--
--   The proof runs the doubling chain of `finrank_eq_one_or_two_or_four_or_eight` with an embedding
--   carried alongside it: `realCompEmb` starts at `A₀`, `CompEmb.double` steps it along each
--   `Aₖ ↦ double Aₖ uₖ₊₁`, and the three base identifications of `Composition/Isomorphisms.lean`
--   rename the source at each step, `CD ℝ ↦ ℂ`, `CD ℂ ↦ ℍ`, `CD ℍ ↦ 𝕆`. Each branch of the chain
--   ends when the range is everything; the last branch cannot fail to, because its range already
--   has dimension `8`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L331-L365
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L331-L365

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]

theorem CompositionAlgebra.hurwitz_classification :
    (∃ f : C ≃ₗ[ℝ] ℝ, IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] ℂ, IsCompIso f) ∨
      (∃ f : C ≃ₗ[ℝ] ℍ[ℝ], IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] Octonion, IsCompIso f) := by sorry
