-- Prove2me | Theorems.hex_1c.hex_66.Thm_P2M_DirectedVanKampen_PushoutFunctor_functorOnHomOfCovered_apply_left__d666c912d3da
-- name    : P2M_DirectedVanKampen_PushoutFunctor_functorOnHomOfCovered_apply_left__d666c912d3da
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:57:14.318058+00:00
-- url     : https://prove2.me/theorems/1c665bb5-883e-5df8-84a5-210b1aabc932
-- title:
--   P2 M Directed Van Kampen Pushout Functor functor On Hom Of Covered apply left  d666c912d3da: P2 M Directed Van Kampen Pushout Functor functor On Hom Of Covered apply left  d666c912d3da
-- statement:
--   The P2 M Directed Van Kampen Pushout Functor functor On Hom Of Covered apply left  d666c912d3da construction uses the P2 M Directed Van Kampen Pushout Functor functor On Hom Of Covered apply left  d666c912d3da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_descent_helpers.lean#L243-L245
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_descent_helpers.lean#L243-L245

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Theorems.hex_7e.hex_0a.Thm_Dipath_covered_partwise_covered_partwise_of_covered

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped unitInterval Classical FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
noncomputable section
open DirectedVanKampen
open FundamentalCategory DiSubtype CategoryTheory
variable {X : dTopCat.{u}} {X₁ X₂ : Set X}
variable (hX : X₁ ∪ X₂ = Set.univ)
variable (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂)
local notation "i₁" => dTopCat.DirectedSubsetHom $ Set.inter_subset_left
local notation "i₂" => dTopCat.DirectedSubsetHom $ Set.inter_subset_right
local notation "j₁" => dTopCat.DirectedSubtypeHom X₁
local notation "j₂" => dTopCat.DirectedSubtypeHom X₂
open DirectedVanKampen.PushoutFunctor
open Dipath Dipath.covered Dipath.covered_partwise
variable {x y : X} {C : CategoryTheory.Cat.{u, u}}
variable (F₁ : (dπₓ (dTopCat.of X₁) ⟶ C)) (F₂ : (dπₓ (dTopCat.of X₂) ⟶ C))
variable (h_comm : (dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_left)) ≫ F₁ =
                  ((dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_right)) ≫ F₂))
local notation "F_obj" => FunctorOnObj hX F₁ F₂
variable {F₁ F₂}
local notation "F₀" => FunctorOnHomOfCovered hX h_comm

theorem P2M_DirectedVanKampen_PushoutFunctor_functorOnHomOfCovered_apply_left__d666c912d3da {γ : Dipath x y} (hγ : range γ ⊆ X₁) :
    F₀ (covered_partwise_of_covered 0 (Or.inl hγ)) = FunctorOnHomOfCoveredAux₁ hX h_comm hγ := by sorry

alias «DirectedVanKampen».«PushoutFunctor».«functorOnHomOfCovered_apply_left'» := P2M_DirectedVanKampen_PushoutFunctor_functorOnHomOfCovered_apply_left__d666c912d3da
