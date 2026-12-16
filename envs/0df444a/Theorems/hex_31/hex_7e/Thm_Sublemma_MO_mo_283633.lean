-- Prove2me | Theorems.hex_31.hex_7e.Thm_Sublemma_MO_mo_283633
-- name    : Sublemma.MO.mo_283633
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:10.1548+00:00
-- url     : https://prove2.me/theorems/317eab26-f722-5709-97b0-1c9128bc30ec
-- title:
--   An identity bimonad preserving finite limits and colimits
-- statement:
--   On the category of types in any universe, construct a bimonad whose underlying functor preserves finite limits and colimits and whose precomposition and postcomposition functors on endofunctors preserve equalizers.
-- source:
--   https://mathoverflow.net/questions/283633

import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Equalizers

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

structure Bimonad (C : Type u) [Category.{v} C] extends CategoryTheory.Monad C, Comonad C where
  distributive : toFunctor ⋙ toFunctor ⟶ toFunctor ⋙ toFunctor
  distributive_unit : ∀ X : C,
    η.app (toFunctor.obj X) ≫ distributive.app X = toFunctor.map (η.app X)
  distributive_counit : ∀ X : C,
    distributive.app X ≫ ε.app (toFunctor.obj X) = toFunctor.map (ε.app X)
  distributive_mul : ∀ X : C,
    μ.app (toFunctor.obj X) ≫ distributive.app X =
      toFunctor.map (distributive.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (μ.app X)
  distributive_comul : ∀ X : C,
    toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (distributive.app X) =
      distributive.app X ≫ δ.app (toFunctor.obj X)
  unit_counit : ∀ X : C, η.app X ≫ ε.app X = 𝟙 X
  mul_counit : ∀ X : C, μ.app X ≫ ε.app X = toFunctor.map (ε.app X) ≫ ε.app X
  unit_comul : ∀ X : C, η.app X ≫ δ.app X = η.app X ≫ η.app (toFunctor.obj X)
  mul_comul : ∀ X : C,
    μ.app X ≫ δ.app X = toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
      toFunctor.map (μ.app X)

namespace Sublemma.MO
theorem mo_283633 : ∃ B : Bimonad (Type u),
    PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) := by sorry
end Sublemma.MO
