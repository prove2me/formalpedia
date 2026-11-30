-- Prove2me | Theorems.hex_1c.hex_22.Thm_FundamentalCategory_map_eq
-- name    : FundamentalCategory.map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:22.362234+00:00
-- url     : https://prove2.me/theorems/1c228e9c-27b2-5ee5-8408-de320ae90ff4
-- title:
--   Fundamental Category: map eq
-- statement:
--   The Fundamental Category construction uses the map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L209-L210
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L209-L210

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u v
variable {X : Type u} {Y : Type v} [DirectedSpace X] [DirectedSpace Y] {x₀ x₁ : X}
open scoped unitInterval
noncomputable section
open FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid

theorem FundamentalCategory.map_eq {X Y : dTopCat} {x₀ x₁ : X} (f : D(X, Y)) (p : Dipath.Dihomotopic.Quotient x₀ x₁) :
  (dπₘ f).toFunctor.map p = p.mapFn f := by sorry
